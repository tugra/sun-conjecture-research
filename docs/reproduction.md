# Reproduction and evidence

The four Lean source files and dependency manifest are preserved from the original source-matched checkpoints. The historical local runs recorded 72 + 5 + 5 + 5 successful named axiom audits. This is historical evidence, not a new build or independent verification.

Install elan and use the pinned lean-toolchain and lake-manifest.json. From the repository root, run:

```sh
lake exe cache get
lake env lean proofs/A001157TwoPrimeTransfer.lean
lake env lean proofs/drafts/A001157MixedLiftBounds.lean
tmp=$(mktemp -d)
lake env lean --root=proofs/drafts -o "$tmp/A001157MixedValuationBridge.olean" proofs/drafts/A001157MixedValuationBridge.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root=proofs/drafts proofs/drafts/A001157MixedActualBudgets.lean' sh "$tmp"
```

Inspect every #print axioms output. The historical audit permitted propext, Classical.choice and Quot.sound only. The commands above have not been executed during this export. The Lake configuration is preserved for dependency resolution; use the explicit module commands rather than assuming the default library target is present.

The selected Python experiments use the standard library; a001157_sorted_endpoint.py imports a001157_pure_limit_anchor.py from the same directory. Inspect parameters and resource requirements before execution. They were not rerun for this export and are not a complete certificate.

## Source inventory

- `lean-toolchain`: `0e037f58f9a1aa2d5139277bcc4be0061ebeeb05`
- `lakefile.toml`: `090984370345e71b1afb54ba1f237c6f113ec2d2`
- `lake-manifest.json`: `2415167fbc175d30230cc57d53b7ca1c4e5eef50`
- `proofs/A001157TwoPrimeTransfer.lean`: `08c8287a3233dedab1f4a3c97dcac76df4a508b3`
- `proofs/drafts/A001157MixedLiftBounds.lean`: `3df3c0426a9d7babb4d5b2df218758653e1e6e49`
- `proofs/drafts/A001157MixedValuationBridge.lean`: `6429c8fb67d08b8d3b92ea488b58e38c7113f4d0`
- `proofs/drafts/A001157MixedActualBudgets.lean`: `1de3ea69fa5503de2ba32aa65e2f9ddb55a4f1eb`
- `experiments/a001157_three_prime_lower_base.py`: `03ce17fe90798004d1c48be71c1ce87e616c76a5`
- `experiments/a001157_six_change_interval.py`: `7b80591f157358e268084731412e96fd2806d339`
- `experiments/a001157_residual_endpoints.py`: `2d289ec064406f2b560ee55e392052ab10d7fc43`
- `experiments/a001157_sorted_endpoint.py`: `63322717827464e5755cbc24e451ab5e1c23ca87`
- `experiments/a001157_pure_limit_anchor.py`: `37c9c582aa3f711c61cbc53a19e0a46d1cee315b`
