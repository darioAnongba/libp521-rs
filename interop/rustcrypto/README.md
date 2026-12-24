# Differential reference

This unpublished development dependency freezes the wallet at
`8ff23abd8edf13bfee864e5136e9fdfdd74c1eee`. Its separate copy of the
protocol, scalar, curve and SHAKE code keeps comparisons independent.
Only the paths to the shared fixtures and Kani harness and the doctest
configuration differ from the original source. Do not use it as a wallet
backend. Keep changes limited to reference maintenance.

The separate lockfile pins standalone proof and comparison jobs.
The root lockfile governs the development dependency in Rust tests.
