# Reproduce the finite evidence

The two historical `check.py` scripts in `reproduce/C01-r1/` and `reproduce/D01/` are exact source bytes. They are scientific check scripts, not proofs by exhaustive computation for all parameters. They were inspected and replayed with sanitized environment variables, temporary/local working directories and no network or credentials. The archived logs and result JSON in `evidence/original/` are original bytes; `evidence/replay/` holds the actual R03 replay output and exit codes. They matched byte-for-byte in the R03 environment.

```sh
python -m venv .venv
. .venv/bin/activate
pip install -r reproduce/requirements.txt
python reproduce/verify_catalog.py
python reproduce/run.py
```

Test environment: Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0; one OpenBLAS thread; Linux. The replay script compares both stdout and JSON to exact source bytes. Floating diagnostics may differ in the last digits on another platform; inspect them and the exact integer/rational fields before interpreting a byte mismatch as a scientific error. Do not execute the frozen historical intake-verification script in `objects/`; it is a dependency of the original review method and needs private inputs. It is not used by the new replay.

C01-r1 includes exact finite family moments, ranks and pencils for selected $k=3,\ldots,10$, the historical B03 comparator checks (not a primary R03 result), and floating spectral diagnostics. D01 includes independent finite family checks, 1,022 four-state word probabilities, 518 selected integer-gap cylinder checks including 348 zero-gap cases, plus numerical compression and entropy diagnostics. Original logs document the precise ranges and pass counts. No new experiment, new proof review, or independent external apparatus test was conducted. The native checker tests digest/role/closure and acyclicity, not scientific truth or full protocol schema conformance.

Public availability: see [public object map](provenance/public-availability.json). The public verifier checks the closed public selection and retained exact historical bytes, not private administrative dependency closure. Historical descriptions refer to the frozen candidate.
