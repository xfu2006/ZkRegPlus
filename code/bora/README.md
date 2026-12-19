# bora

Reference implementation of **BORA**, a *bulk regex zero-knowledge
non-membership* (zk-BuNR) system: it proves that committed documents
match **no** regex in a large published collection (e.g. 38,875 ClamAV
logical signatures), at near-linear cost in document length. It is
strictly a **non-match** prover — it does not prove (at this moment) that a document *does*
match. A tiered approximation (CP / SDE / DFA) feeds a folding prover
(`FoldPot`: modified SuperNova + CycleFold with lookups) and a Groth16
decider on the BN254/Grumpkin cycle.


> **Paper:** BORA: Bulk Zero-Knowledge Discharging of Regex Collections
> via Tiered Approximation. To appear at USENIX Security 2027.

## 1. Verifying this artifact, in four steps

Cheapest first; each step stands alone, and step 1 needs neither a Rust
build nor a full run. Requirements: section 3. **Run the artifact
inside an isolated VM or container** — see section 4 first.

### Step 0 — install

**Unpack the artifact in a sub-directory — never at `/` or inside
another git repository.** At `/` it
becomes the Cargo workspace root and the Zombie baseline's out-of-tree
`circ` build fails.

```bash
python3 scripts/INSTALL.py --data all
```

Run it as a normal user (not with `sudo`) inside `tmux`. It runs in the
foreground for about 1.5 h. Log in again afterwards so `rustup` is on
`PATH` for `host_check.sh`.

Installs the pinned Rust 1.76.0 and the apt build deps if missing, then
fetches all five data packs (~5.8 GB). For individual packs, run
`INSTALL.py` with no arguments and use its menu.

| `--data` | Contents | Size | Needed by |
|----------|----------|------|-----------|
| `paper_data` | recorded run logs | 0.05 GB | step 1 (`figs`) |
| `dna` | chr17 corpus + Reef baseline | 0.43 GB | `dna`, `reef` |
| `binexec` | CentOS binaries | 1.5 GB | `clam`, `scale_clam` |
| `email` | Enron corpus | 3.8 GB | `dlp`, `scale_dlp`, `zombie` |
| `zombie` | Zombie (NSDI'24) baseline | 0.04 GB | `zombie` |


### Step 1 — regenerate the paper's tables (~1 min, no full runs)

```bash
python3 scripts/PAPER_DATA.py --run figs
```

Re-runs every table generator over the recorded run logs and compiles
`data/paper_data/pdf/list_figures.pdf` (4 pages) — the paper's tables
and figures. Needs `pdflatex`.

### Step 2 — laptop-scale runs of the system itself

**Minimal working example.**

```bash
python3 scripts/PAPER_DATA.py --run dry_run --items dlp
```

The whole pipeline, from the rule database to the final proof, on about
25 DLP rules and 100 e-mails (cost in the table below). It needs the
`email` data pack and runs in the background. Follow it with
`tail -F /tmp/bora/SUMMARY.log`. The line `OK     dlp` means that it
passed, `FAIL   dlp` that it failed (see section 6).

**Dry run — the whole pipeline, thinned.**

```bash
python3 scripts/PAPER_DATA.py --run dry_run --items A
```

All ten leaves against deterministically thinned inputs: **~2 h
wall, ~30 GB peak RSS** (sequential, so the peak is the largest leaf,
not the sum). Needs all five data packs (step 0). A smoke test only —
**its numbers are not the paper's**. Its raw data, fragments and PDF go
under `raw_data/dry/`, `figs/dry/` and `pdf/list_figures.dry.pdf`, so the
step 1 PDF is never replaced. Use step 3 for the reported results. Dry runs,
scale sweeps and tests fold with the lookup check off, so their final
proofs print `verdict=UNBOUND` and bind neither the lookup table nor
the words (the paper runs, with the check on, print `verdict=PASS`).
The `dlp`, `dna` and `clam` dry runs also use a light decider, which
leaves out the check of the last folding step and the CycleFold and
CyclePair checks. The full runs of these three use the complete decider.

For a small experiment, run only the items you need: one with
`--items dlp`, several with `--items dlp,clam`, or pick from the menu
(`python3 scripts/PAPER_DATA.py`, then `dry_run`).

| `--items` | Leaf | Dry cost | Needs `--data` |
|-----------|------|----------|----------------|
| `dlp` | DLP | 2.4 min / 6.5 GB | `email` |
| `dna` | Dna | 7.0 min / 15.9 GB | `dna` |
| `clam` | Clamav | 8.7 min / 17.1 GB | `binexec` |
| `zombie` | Zombie | 15.5 min / 30.3 GB (cold) | `zombie,email` |
| `reef` | Reef | 31.9 min / 28.5 GB | `dna` |
| `lkup` | Analyze lkup | 3.5 min / 8.3 GB | `email,dna,binexec` |
| `scale_clam` | Scale-ClamAV | 7.3 min / 5.2 GB | `binexec` |
| `scale_dlp` | Scale-DLP | 8.5 min / 13.0 GB | `email` |
| `effective` | Effectiveness | 4.2 min / 11.6 GB | `email,dna,binexec` |
| `dlp_corpus` | Dlp corpus regen | 2.0 min / 2.5 GB | `email` |

### Step 3 — full reproduction

```bash
bash scripts/debug/host_check.sh      # read-only pre-flight, expect FAIL count 0
python3 scripts/PAPER_DATA.py --run full_run --items A
```

All ten leaves in sequence (`dlp_corpus` first): **~6.3 days wall,
up to 952 GB peak RSS.** The run self-detaches and survives
logout; follow it with `tail -F /tmp/bora/SUMMARY.log` (verdicts) and
`tail -F /tmp/bora/CURRENT_JOB.log` (live leaf). The `dlp` leaf can
log nothing for hours. This is normal. One failing leaf does
not stop the rest — see section 6. At the end the run rebuilds
`data/paper_data/pdf/list_figures.pdf` from your data (`FIGS built` in
`SUMMARY.log`).

Leaves also run individually (`--items dna`, `--items clam,dlp`, or the
menu). `--items dna` is the cheapest full reproduction of a paper
column.

| `--items` | Leaf | Full cost | Needs `--data` |
|-----------|------|-----------|----------------|
| `dlp` | DLP | 58.6 h / ~700 GB | `email` |
| `dna` | Dna | 5.8 h / 529 GB | `dna` |
| `clam` | Clamav | 23.6 h / ~900 GB | `binexec` |
| `zombie` | Zombie | 44.4 h / 952 GB | `zombie,email` |
| `reef` | Reef | 5.0 h / 29 GB | `dna` |
| `lkup` | Analyze lkup | 1.8 h / 73 GB | `email,dna,binexec` |
| `scale_clam` | Scale-ClamAV | 7.1 h / 148 GB | `binexec` |
| `scale_dlp` | Scale-DLP | 3.7 h / 165 GB | `email` |
| `effective` | Effectiveness | 1.9 h / 73 GB | `email,dna,binexec` |
| `dlp_corpus` | Dlp corpus regen | 2.5 h / 132 GB | `email` |

The `dlp`, `clam`, `zombie` and `dlp_corpus` walls were measured
2026-11 (every job now proves a decider, and Zombie times the same 32
samples per size). The other costs were measured 2026-08.

## 2. Claim -> experiment map

Costs measured 2026-08 (four walls 2026-11, see step 3); wall
covers a whole leaf (build, DB, folding, decider, teardown). dlp/clam
RSS are derived provisioning floors, not metered peaks.
`R` = `data/paper_data/run_data/data/raw_data`.

| Command | Paper artifact (label) | `--data` | Cost | Result file |
|---------|------------------------|----------|------|-------------|
| `--run figs` | Tables 1-11 + Fig. 8, all labels | `paper_data` | ~1 min | `data/paper_data/pdf/list_figures.pdf` |
| `full_run --items dna` | Table 3 Dna col (`tbl:overall-perf`), T8 Dna (`tbl:component-cost`), T9 BORA cells (`tab:dna-reef-bora`), T4 (`tab:compare-all`) | `dna` | 5.8 h / 529 GB | `R/jet1tb/full_dna.tgz` |
| `full_run --items clam` | Table 3 Mal col, T8 Mal, T4 | `binexec` | 23.6 h / ~900 GB | `R/jet1tb/full_clam.part{1,2}.tgz` |
| `full_run --items dlp` | Table 3 Dlp col, T8 Dlp, T11 BORA basis (`tab:compare-zombie-bora`), T4 | `email` | 58.6 h / ~700 GB | `R/jet1tb/full_dlp.part{1,2}.tgz` |
| `full_run --items zombie` | Table 10 (`tab:zombie-data`), T11 + T4 Zombie cells | `zombie,email` | 44.4 h / 952 GB | `R/jet1tb/run_zombie_regex_zombie_international.log` |
| `full_run --items reef` | Table 9 Reef buckets, T4 Reef row | `dna` | 5.0 h / 29 GB | `R/jet1tb/reef_sample_run.log` |
| `full_run --items lkup` | Table 7 (`tbl:lkup`) | `email,dna,binexec` | 1.8 h / 73 GB | `R/any_server/lookup_stats.dat` |
| `full_run --items effective` | Tables 2, 5, 6 (`tab:eff-pair`, `tab:eff-size`, `tab:eff-size-dlp`) | `email,dna,binexec` | 1.9 h / 73 GB | `R/any_server/eval_effective.txt` |
| `full_run --items scale_clam` | Fig. 8 (`fig:scale-regex`) | `binexec` | 7.1 h / 148 GB | `R/any_server/scale_data_{readelf,gdb}.tgz` |
| `full_run --items scale_dlp` | Fig. 8 (`fig:scale-regex`) | `email` | 3.7 h / 165 GB | `R/any_server/scale_data_dlp_{2,6}.tgz` |
| `full_run --items dlp_corpus` | Dlp corpus + job list read by `dlp` and `effective` (App. C.1 funnel, `corpus.stat`) | `email` | 2.5 h / 132 GB | `R/jet1tb/dlp_corpus.{tgz,json,sha256}`, `data/paper_data/dlp/cfg/` |

`SUMMARY.log`'s `wall=` covers a whole leaf, so it exceeds the paper's
per-phase cells — Table 3's Mal folding wall of 15.67 h comes from the
same clam run whose whole-leaf wall is 23.6 h above. A leaf overwrites
its result file; `--run figs` then rebuilds the affected tables from
your run.

Timings are hardware-dependent and are not expected to match the
paper's. Counts and constraint sizes should reproduce, but DB
construction iterates hash maps unsorted, so lookup elements land in a
different order each build — treat an exact match on constraint counts
as expected, not guaranteed.

## 3. Requirements

- Rust **1.76.0**, pinned in `rust-toolchain` — do **not** change it
  (the vendored arkworks/Sonobe forks are bound to it).
- `lld` linker; the runners force `RUSTFLAGS="-C
  link-args=-fuse-ld=lld -Awarnings"`.
- Linux; tested on **Ubuntu 24.04 LTS**. `INSTALL.py` uses `apt-get`
  and Debian package names — on other distributions install the
  equivalents of its `APT_PACKAGES` and `RUN_APT_PACKAGES` (and
  `ZOMBIE_APT_PACKAGES` for the `zombie` leaf) yourself.
- Python 3 (3.12 on 24.04).
- **Step 1 also needs `pdflatex`** with geometry, booktabs, tikz,
  pgfplots, hyperref (TeX Live >= 2021); `INSTALL.py --toolchain`
  installs the three Ubuntu texlive packages.
- `INSTALL.py` installs `numactl` and `time` by default
  (`RUN_APT_PACKAGES`), and `--skip-run-tools` skips them. Without
  `numactl` a run degrades to one unpinned process per leaf. `time`
  provides `/usr/bin/time -v` for measuring peak memory by hand.
- `vm.max_map_count`: every run raises this kernel knob (target
  1,073,741,824) and **aborts** below it — full runs exhaust the stock
  65,530 otherwise. Without root, `export ZKR_SKIP_MAP_COUNT_CHECK=1`
  bypasses the gate (safe only for `figs`). See
  `docs/TROUBLESHOOTING.md`.

**Hardware** (measured 2026-08; per-leaf detail in section 2):

| Step | Example | Wall | Peak RSS |
|------|---------|------|----------|
| minimal example | `dry_run --items dlp` | 2.4 min | 6.5 GB |
| pipeline smoke test | `dry_run --items A` | ~2 h | ~30 GB |
| ------------------- | ---------------------- | ------------------- | -------- |
| cheapest full leaf | `full_run --items dna` | 5.8 h | 529 GB |
| largest full leaf | `full_run --items zombie` | 44.4 h | 952 GB |
| all 10 full leaves | `full_run --items A` | ~151 h (sequential) | 952 GB |

**Reference machine.** All full-run costs above were measured on a
128-core / 961 GiB Linux server. `zombie`'s
952 GB peak leaves under 10 GB of headroom there — a host with less
memory OOMs rather than running slowly.

**Disk.** Clone onto the attached volume (`/media/volume/<name>`),
not into `~` on the 60 GB root disk; a full run needs at least 180 GiB free
there at launch (a volume of about 250 GB), and hour 0 refuses below that.
No swapfile is needed. Passwordless `sudo -n` is used for the `/tmp` bind
mounts (small `/tmp` only) and the `vm.max_map_count` sysctl; without it
hour 0 refuses and prints the commands to run by hand.

## 4. Ethics and safety

- `INSTALL.py` downloads **real malware-scan targets** (CentOS 7 system
  binaries, scanned against the ClamAV rule base) and the Enron e-mail
  corpus.
- **Enron corpus — obtained, not redistributed.** We host no copy and
  ship no message content, only file paths. The 96 same-sample e-mails
  are rebuilt from the installed corpus by path and SHA-256 (`ids.tsv`,
  `same_fixture.py`). The 5 Zombie violation tests ship only their
  synthetic bodies (rebuild in `data/src_sig/ms_dlp/docs/ZOMBIE_BUGS.md`).
  `INSTALL.py` downloads a public release — deemed public domain for
  research use — and checks a recorded SHA-256 digest. Used only as a
  bulk text workload: BORA proves non-match, and the paper reports
  aggregate counts and timings, never message content.
- **Handle it as personal data.** The corpus is real correspondence
  that was never scrubbed — published audits report hundreds of Social
  Security numbers and dozens of credit-card numbers still in it. Run
  the artifact inside an isolated VM or container, do not redistribute
  the corpus, and remove it when you are finished. Use is subject to
  your own institution's policies and applicable law.
- **No downloaded binary is ever executed** — the pipeline only reads
  their bytes as scan input. No destructive host side effects.
- Network egress happens only during `INSTALL.py` (the Enron source,
  Zenodo, GitHub, apt/pip) and the **first** `cargo` build (section 7).

## 5. Repository layout

```
bora/
├── crates/          Rust workspace crates
│   ├── zkregplus/       ZK framework (gadgets, circuit mappers, driver)
│   ├── data_processor/  signature parsing, AC-DFA, discharge prover
│   └── utils/           logging, timers, global config, nibble packing
├── vendor/          patched / vendored deps (see vendor/PATCHES.md)
├── scripts/         PAPER_DATA.py (run menu), INSTALL.py (data install)
├── data/            inputs: signatures, samples, per-experiment configs
│   └── paper_data/      the paper's recorded runs + table generators
├── Cargo.toml  Cargo.lock  rust-toolchain
└── docs/            ARCHITECTURE.md, TROUBLESHOOTING.md
```

Paper design mapped onto these modules, with the generator behind each
table: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md).

## 6. On failure

Every run appends a verdict line to `/tmp/bora/SUMMARY.log` and
symlinks the live log at `/tmp/bora/CURRENT_JOB.log` (+`_part2` for
2-part leaves). A failed leaf packs one triage tarball under
`data/paper_data/run_data/data/raw_data/failed_tgz/`. Known errors, by
verbatim string: [`docs/TROUBLESHOOTING.md`](docs/TROUBLESHOOTING.md).

A failed leaf leaves the result file that `INSTALL.py --data paper_data`
shipped (the paper's recorded run) in place, so `--run figs` and the
final PDF then mix recorded and new values. Before comparing tables,
check that `SUMMARY.log` shows `OK` for every leaf. Rerun each leaf
without `OK` (failed, or cut off by a VM restart) with
`--items <leaf>[,<leaf>...]`. Each launch starts a new `SUMMARY.log` and
keeps the older ones as `SUMMARY.*.log`. A reboot empties `/tmp/bora`.
When `/tmp` has under 250 GiB free and the clone is on another disk
(e.g. a 60 GB root disk), the logs survive in `../../.bora_tmp/bora/`
(from `bora/`). Otherwise note each `OK` as it appears.

## 7. Vendored dependencies and license

`vendor/` holds patched arkworks crates (pairing support in R1CS) and a
Sonobe fork (adding `foldpot`); what each fork changes and why:
[`vendor/PATCHES.md`](vendor/PATCHES.md). One dep is fetched from
GitHub rather than vendored — Espresso Systems' `subroutines`, pinned
in `Cargo.lock` (`8698369`) — so the first build needs network access.

This project's own code is **MIT** ([`LICENSE`](LICENSE)); vendored
deps keep their upstream licenses (arkworks MIT/Apache-2.0, Sonobe
MIT), and the transitive `priority-queue` crate is used under
**MPL-2.0**. The GPL-3.0 `circom` and unlicensed `noname` frontends
that Sonobe ships were **removed** (unused), so the artifact carries no
strong-copyleft or unlicensed code.
