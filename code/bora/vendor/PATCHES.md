# Vendored / patched dependencies

Three vendoring mechanisms cooperate; breaking any one causes link-time
surprises. All are bound to Rust **1.76.0** — do not bump versions without
regenerating the forks.

## 1. arkworks forks (`vendor/dependency/`)

The root `Cargo.toml` `[patch.crates-io]` redirects these crates to local
paths under `vendor/dependency/`:

- `ark-r1cs-std`  → `vendor/dependency/r1cs-std`
- `ark-bn254`     → `vendor/dependency/ark-curves-cherry-picked/bn254`
- `ark-grumpkin`  → `vendor/dependency/ark-curves-cherry-picked/grumpkin`
- `ark-relations` → `vendor/dependency/ark-relations`
- `ark-groth16`   → `vendor/dependency/ark-groth16` (T934, below; also
  patched in `vendor/sonobe_mod/Cargo.toml`)

**What they change:** `ark-r1cs-std` and the two cherry-picked curve crates
**add pairing support in R1CS** for BN254/Grumpkin (needed by the Groth16
decider and the cyclefold circuits here), on top of arkworks v0.4.0, without
pulling in unrelated post-v0.4.0 changes that would break compatibility.
Their edits, against the upstream commit they start from:

**`ark-r1cs-std`**, from
[winderica/r1cs-std](https://github.com/winderica/r1cs-std) at `8e71ee5`
(branch `cherry-pick`: v0.4.0 plus the zero-point fixes #124 and #126).

- New `src/pairing/bn/mod.rs` and
  `src/groups/curves/short_weierstrass/bn/mod.rs`: the pairing gadget for BN
  curves, adapted from the upstream `bls12` modules. The Miller loop follows
  `ATE_LOOP_COUNT` and adds the two Frobenius line steps of BN curves. The
  final exponentiation is Algorithm 10 of
  [ePrint 2015/192](https://eprint.iacr.org/2015/192.pdf). Both modules are
  registered in the three parent `mod.rs` files.
- `src/fields/fp/mod.rs`: `add` and `mul` build the same linear combinations
  directly, without repeated `lc!()` sums. This is faster and does not change
  the value of any row. New `is_zero_adv`: the same three constraints as
  `is_zero`, but the caller supplies the inverse as a hint. A wrong hint cannot
  give a wrong result.
- `src/bits/boolean.rs`: the booleanity constraint `(1 - a) * a = 0` is built
  directly in the same way. New helper `new_boolean_witness`.
- Build only: `src/lib.rs` no longer turns warnings into errors, three
  redundant `borrow()` calls are gone (`short_weierstrass/mod.rs`,
  `twisted_edwards/mod.rs`), and the `[profile.*]` sections are removed from
  `Cargo.toml`.

**`ark-bn254` and `ark-grumpkin`**, from
[arnaucube/ark-curves-cherry-picked](https://github.com/arnaucube/ark-curves-cherry-picked)
at `5d56cc2` (branch `cherry-pick`).

- `bn254/src/constraints/pairing.rs` is new: it defines `PairingVar` for BN254
  on top of the `bn` gadget above, with a bilinearity test.
- `grumpkin/src/curves/mod.rs`: `is_in_correct_subgroup_assuming_on_curve`
  always returns `true`. **This is safe.** Grumpkin has prime order (cofactor
  1), so every point on the curve is in the group, and the stock check
  `[order]P == 0` can never fail. The curve equation is still checked
  separately, by `is_on_curve`. Only the cost of the redundant scalar
  multiplication goes away.
- `Cargo.toml` files of `bn254`, `bls12_377` and `curve-constraint-tests`:
  `ark-r1cs-std` points to the local fork. The other curves in this directory
  are unused upstream copies.

`ark-relations` is the exception: it is **hand-edited in the constraint-system
core and none of it is about pairings**. Every measurement in the paper is
built on top of these edits, so they are listed in full:

- `src/r1cs/constraint_system.rs:75,85` — `lc_map` and `lc_assignment_cache`
  change from `BTreeMap<LcIndex, _>` to an index-addressed `Vec<Option<_>>`;
  the unused `cache_map` is dropped. `LcIndex` is allocated densely from 0, so
  this is a lookup-cost change only — the stored LCs and the ascending-index
  iteration order match the `BTreeMap`. The inlining loop
  (`transform_lc_map_old_worker`, `:384-500`) is rewritten to walk `0..=max_idx`
  and skip `None` slots; a deleted LC becomes `None` instead of a removed key.
- `src/r1cs/constraint_system.rs:284-291` — the `#[cfg(feature = "std")]`
  `ConstraintTrace::capture()` call in `enforce_constraint` is commented out
  (setting `default-features = false` on `ark-r1cs-std` did not disable it), so
  `constraint_traces` stays empty. Diagnostics only: the reader at `:1111`
  already guards on the vector's length, and `:1114` says so in the message.
- `src/r1cs/constraint_system.rs:469,486` — `transform_lc_map` is narrowed to
  the *inlining* case. New witness variables are no longer accepted:
  `assert!(num_new_witness_variables == 0)`, and the outlining branch is
  commented out. Nothing in this build outlines — `inline_all_lcs` (`:902`)
  passes an empty transformer and `OptimizationGoal` is never set away from its
  default — and the assert makes a violation loud rather than silent.
- `src/r1cs/impl_lc.rs:49-51` — `LinearCombination::compactify` runs its
  sort-and-dedup **only when the LC has at most 1000 terms**; longer LCs are
  returned untouched (the stock body is retained as `compactify_old`). This is
  the one edit that changes what the R1CS *looks like*: a long row may carry
  unsorted and duplicated column entries. Its **value is unchanged** — a row is
  evaluated as a sum, so duplicates add back to the same field element and the
  satisfied/unsatisfied verdict is identical — but the matrices are no longer
  in canonical form, so a nonzero-entry count read off them is an upper bound,
  not the stock arkworks figure. `num_constraints` is unaffected.
- `src/r1cs/mod.rs:32` — `LcIndex` additionally derives `Hash`.
- T934: `ConstraintSystem::committed: Option<(usize, usize)>` and
  `ConstraintSystemRef::set_committed(s, m)` record ONE contiguous witness
  range `[s, s + m)` that the Groth16 fork commits to (a second call
  panics). Bookkeeping only: no constraint, variable or assignment changes.
- Not on the measured path: `report_max_lc_len` (`constraint_system.rs:322`, a
  debug probe) and the rayon-parallel inliners `transform_lc_map_new_1` /
  `_new_2` (`:506`, `:647`), both dead — the dispatcher at `:352` hard-codes
  `b_new = false` because the single-threaded version measured faster.

**Net effect on semantics:** the constraint system this fork builds is the one
stock ark-relations v0.4.0 would build, with a single representation-level
exception (rows over 1000 terms left uncompactified, above), which changes a
row's encoding but not its value.

**`ark-groth16` (T934, commit-and-prove decider).** Registry 0.4.0 copied
verbatim, then edited in four files so that the witness range recorded by
`set_committed` gets its own pairing base delta_1 (Mirage-style split):
`data_structures.rs` adds `Proof::d`, `VerifyingKey::delta_d_g2`,
`PreparedVerifyingKey::delta_d_g2_neg_pc` and `ProvingKey::{delta_d_g1,
d_query, commit_start, n_commit}`; `generator.rs` moves the committed
columns from `l_query` into `d_query` (scaled by delta/delta_1, R9 assert:
no zero and no duplicate column); `prover.rs` computes
`D = MSM(d_query, a_S) + kappa [delta]_1` (or takes a precomputed `D`),
runs the `l_query` MSM over the other wires and subtracts
`kappa [delta_1]_1` from `C`; `verifier.rs` adds the fourth Miller pair
`e(D, delta_1)`. With no recorded range (m = 0) delta_1 = delta, D is the
identity, and the stock key and proof fields are unchanged.
`constraints.rs` (feature `r1cs`, never enabled here) is not updated.

## 2. Sonobe fork — `foldpot` (`vendor/sonobe_mod/`)

A fork of [Sonobe](https://github.com/privacy-scaling-explorations/sonobe)
forked at commit `21ff3cf1ab825dd1c741cf0f028ac5934ef0f19d`. It **adds the
`foldpot` folding scheme** in
`vendor/sonobe_mod/folding-schemes/src/folding/foldpot/` — a modified
SuperNova + CycleFold with lookups (Hab22 / CQ / Mangrove).

**Edits to upstream files.** Everything outside `foldpot/` is in
[`sonobe_mod.patch`](sonobe_mod.patch), a patch against the commit above. It
contains every changed line. To rebuild this fork from a clean copy:

```bash
git clone https://github.com/privacy-scaling-explorations/sonobe
cd sonobe && git checkout 21ff3cf1ab825dd1c741cf0f028ac5934ef0f19d
git apply --whitespace=nowarn <bora>/vendor/sonobe_mod.patch
rm -r folding-schemes/src/frontend/{circom,noname} \
      examples/{circom,noname}_full_flow.rs      # see "License-compliance removal"
cp -r <bora>/vendor/sonobe_mod/folding-schemes/src/folding/foldpot \
      folding-schemes/src/folding/
```

The result equals `vendor/sonobe_mod/`. The edits, with paths under
`folding-schemes/src/`:

- `commitment/pedersen.rs`: key generators are derived by hashing a public tag
  (`setup_tagged`), so nobody knows a discrete-log relation among them. New
  `FixedBasePedersenGadget` checks a commitment under a constant key with about
  545 constraints per 256-bit scalar instead of 1,574. New `trim_pp` (a prefix
  of the key) and `pkey_in_affine`.
- `commitment/kzg.rs`: `setup` skips the key parts that are never used, which
  saves memory. `prove_with_challenge` divides by `X - z` with synthetic
  division. New `batch_prove_with_challenge` opens a random combination of
  polynomials at one point.
- `folding/circuits/nonnative/uint.rs`: `enforce_equal_unaligned` groups limbs
  only while the carry cannot wrap around the native field (`carry_lifts`, test
  `test_t1016_carry_cap`). Our tighter limb bounds need this check: the upstream
  grouping could then take one limb too many, which would be unsound. The
  quotient width in the congruence check is rounded up to whole limbs, so the
  circuit shape does not depend on small changes of the bounds. New
  `constant_exact` and `new_variable_with_bits`. An empty matrix row gives one
  zero limb.
- `utils/vec.rs`: vector and matrix operations run in parallel.
  **`poly_from_vec` now reads its input as coefficients**, upstream reads it as
  evaluations and interpolates. The upstream Nova decider circuit still
  interpolates, so it does not match this change. BORA does not use it.
- `folding/circuits/mod.rs`: `CF2` is now the curve's base field, as the pairing
  gadget needs. For BN254 and Grumpkin this is the same field as before. The old
  definition is kept as `CF3`.
- `folding/circuits/nonnative/affine.rs`: new `value()`, and
  `nonnative_affine_to_field_elements` is public.
- `lib.rs`, `folding/nova/`, `folding/circuits/cyclefold.rs`, `commitment/mod.rs`,
  `commitment/ipa.rs`, the examples and `solidity-verifiers/`: API changes only.
  `preprocess` takes a job id, `instances` and `verify` carry an optional
  CyclePair instance, and there are two new error types.
- `folding/mod.rs`: the `hypernova` and `protogalaxy` modules are turned off,
  BORA does not use them.

**Light and complete decider.** The `light-test` cargo feature has no effect on
BORA. Only the upstream Nova decider reads it. The runtime flag `b_light_test`
selects the decider: light in dry runs, complete in full runs. No rebuild is
needed.

Note: `folding-schemes` also has a path dependency on the workspace
`utils` crate (`../../../crates/utils`).

**License-compliance removal:** upstream Sonobe ships two circuit
frontends this project does not use — `frontend/circom` (pulls
`circom`, **GPL-3.0**) and `frontend/noname` (pulls `noname`, **no
license**). Both were removed (the `pub mod circom;`/`pub mod noname;`
lines in `folding-schemes/src/frontend/mod.rs`, the `ark-circom`/
`ark-noname`/`noname` dependencies, and the corresponding example
targets) so the artifact is free of strong-copyleft / unlicensed code.
The `FCircuit` trait (the only part used here) is unaffected.

**Test-only dependency fix:** `folding-schemes/Cargo.toml` gained
`num-bigint = { version = "0.4", features = ["rand"] }` under
`[dev-dependencies]`.  The `#[cfg(test)] mod tests` in
`src/folding/circuits/nonnative/uint.rs` imports
`num_bigint::RandBigInt`, which lives behind that feature, so
`cargo check --all-targets` (and `cargo test`) failed to compile the
crate's lib-test target upstream.  Dev-dependencies are absent from
the release build graph, so no shipped code or measurement changes.

## 3. ClamAV-pipeline forks (`vendor/{rustomaton, aho-corasick}`)

`vendor/{rustomaton, aho-corasick}` are local forks used by the ClamAV
signature pipeline. `crates/data_processor` depends on both by path. Every
edit is marked in-source with a `BORA paper author` comment; the full list:

**`aho-corasick` (fork of 1.1.2) — additive / API-only.** No matching or
construction code is touched; these exist only so `data_processor` can read
the automaton out of the crate.

- `src/util/mod.rs:9` — `pub(crate) mod primitives` widened to `pub mod
  primitives`.
- `src/dfa.rs:190` — added `pub fn num_states()`, returning `self.state_len`.
- `src/util/primitives.rs:736` — added `state_id_to_usize`,
  `pattern_id_to_usize`, `state_id_from_usize`, `pattern_id_from_usize`.

Consumers: `crates/data_processor/src/hex_acdfa.rs` (nibble AC-DFA
construction).

`Cargo.lock` deliberately carries two `aho-corasick` entries — `1.1.2` with no
`source` (the path fork, used by `data_processor`) and `1.1.3` from crates.io
(pulled in by `regex-automata 0.4.7` under `regex`) — because
`[patch.crates-io]` covers only the five arkworks crates, so transitive users
keep the registry copy.

**`rustomaton` (fork of 0.2.1) — one behavioural change, the rest additive.**

- `src/nfa.rs:96-101` — **behavioural.** `big_to_dfa` now dispatches to a new
  `big_to_dfa_new`; the stock body is kept as `big_to_dfa_old`
  (`#[allow(dead_code)]`, `:154`). The subset construction keys its
  set-to-state map on the sorted state vector (`HashMap<Vec<usize>,
  usize>`) instead of on a `BTreeSet<usize>`, which is what makes large NFA
  determinisation tractable here. Until T973 the key was a 64-bit
  `DefaultHasher` digest of that vector, so a collision could merge two
  distinct subsets. The vector itself is now the key, so no merge is
  possible. The alphabet is iterated in sorted order, so `big_to_dfa` state
  numbering is deterministic. `small_to_dfa` (NFAs under 128 states, also
  reached through `minimize`) still iterates the `RandomState` `HashSet`
  alphabet, so its numbering can change from process to process.
- `src/dfa.rs:21` — added `MyHashSet`, a `HashSet<usize>` newtype with an
  order-independent `Hash`, used as a partition key.
- `src/dfa.rs:43` — `DFA`'s fields made `pub` and a `pub raw_str: String`
  field added, carrying the source regex for debugging and reporting. Set at
  `crates/data_processor/src/clamav.rs:655` and `pcre.rs:1292`.
- `src/dfa.rs:84` — added `get_shortest_accepted()` (shortest accepted word
  via `fast_paths`). No caller.
- `src/dfa.rs:123` — added `intersect2()`, a product construction. No caller.
- `src/dfa.rs:190` — added `build_reverse_trans()`, the reverse-transition
  table used by Hopcroft.
- `src/dfa.rs:227` — added `partition_to_mapping()`, a Hopcroft helper.
- `src/dfa.rs:247` — added `dump()`, a small-DFA debug viewer.
- `src/dfa.rs:257` — added `minimize_hop()`, Hopcroft minimisation. Its only
  call site (`clamav.rs:2286`) is commented out, so it is off the measured
  path; the stock `minimize()` is unchanged and still used.

Except for `big_to_dfa`, nothing above replaces or edits an upstream code
path — the stock functions are all still present and still what gets called.

**Nested fourth fork:** `vendor/rustomaton/dependency/logos-0.10.0` is a local
copy of `logos` + `logos-derive` 0.10.0 (28 files), which `rustomaton` depends
on by path, and it is itself modified: `logos-derive/src/util.rs:97-102`
replaces the `panic!("Only one callback can be defined per variant
definition!")` with a plain `let _ = self.callback.insert(callback)`, so a
second `callback` attribute on a variant now silently overrides the first
instead of aborting the build. `LICENSE-MIT` and `LICENSE-APACHE` ship with
the copy; this note is the Apache-2.0 §4(b) change notice.

## Workspace exclusions

The root `Cargo.toml` excludes `data/src_sig/chr17_variants/reef` from
the workspace: it is a vendored third-party crate (Reef, MIT) that the
dna dataset unpacks inside this repo, and Cargo would otherwise abort
with "current package believes it's in a workspace when it's not".
