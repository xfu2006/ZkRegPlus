# Troubleshooting

Entries are keyed on the verbatim, greppable error text.

## `PREFLIGHT ABORT: vm.max_map_count`

Every `PAPER_DATA.py` run checks `/proc/sys/vm/max_map_count` against
1,073,741,824 and quits when it is lower and cannot be raised (a stock
kernel ships 65,530). Fix (free, no memory cost):

```bash
sudo sysctl -w vm.max_map_count=1073741824          # now
echo 'vm.max_map_count=1073741824' | sudo tee \
  /etc/sysctl.d/99-bora.conf && sudo sysctl --system   # persist
```

No root? `export ZKR_SKIP_MAP_COUNT_CHECK=1` bypasses the gate — safe
only for `figs`. A dry run may hit the failure below, and a full run
will.
`ZKR_VM_MAX_MAP_COUNT=<n>` overrides the target.

## `memory allocation of ... bytes failed` / SIGABRT with RAM free

mimalloc hitting ENOMEM on mmap once the process VMA count reaches the
`vm.max_map_count` ceiling: RAM looks free, the allocation still dies.
Same fix as above. Full runs need up to ~475M mappings (`full_dlp`).

## `FileNotFoundError: ... 'pdflatex'`

`--run figs` compiles `list_figures.tex`. Install TeX Live >= 2021
(Ubuntu: `texlive-latex-base texlive-latex-recommended
texlive-pictures`), or run `INSTALL.py --toolchain`. The generators
still run without TeX; only the final PDF compile fails.

## Link error mentioning `ld.lld` or `-fuse-ld=lld`

The runners force `RUSTFLAGS="-C link-args=-fuse-ld=lld -Awarnings"`.
Install `lld` (part of `INSTALL.py --toolchain`'s apt set).

## The `light-test` feature in `crates/zkregplus/Cargo.toml`

This cargo feature has no effect on BORA, so there is nothing to switch.
The runtime flag `b_light_test` selects the decider: light in dry runs,
complete in full runs. `PAPER_DATA.py` sets it through the run mode.

## `PREFLIGHT: NUMA split disabled; one unpinned process per leaf`

The `numactl` launch probe failed (`--preferred-many` unsupported, or a
cpuset excludes the nodes). Not fatal: the
8-job leaves (`clam`, `dlp`) lose their 4+4 two-socket split and run as
one unpinned process — slower, same results. If `numactl` is missing
the run takes the same fallback with no message. `INSTALL.py` installs
it by default (`--skip-run-tools` skips it).

## Run much slower than the quoted cost (laptop)

Proving is compute-bound; a *low-power* thermal profile roughly halves
the clock and doubles wall time. Switch to the performance profile.

## `RUNALL done: N generator(s) failed.` with N > 0

The `figs` PDF still builds — each failed generator's `figs/*.tex`
fragment keeps its previous (possibly stale) content. Scroll up to the
`[FAIL] <generator>.py` line for the cause, usually a missing raw-data
bundle for a leaf you have not run (`--data paper_data` restores the
recorded ones). Success is exactly `RUNALL done: 0 generator(s)
failed.`

## Where the logs are

- `/tmp/bora/SUMMARY.log` — one verdict line per leaf (`wall=`,
  `peak_rss=`, rc).
- `/tmp/bora/CURRENT_JOB.log` (+ `CURRENT_JOB_part2.log`) — symlink to
  the live leaf's log.
- `/tmp/bora/logs/<leaf>_<mode>_<timestamp>/` — per-run spawn logs and
  report files.
- A failed leaf packs one triage tarball:
  `data/paper_data/run_data/data/raw_data/failed_tgz/*_BUNDLE.tgz`.
