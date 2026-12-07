# 2nd Checkin

Date: 30/11/2026

## TODOs from last week

### Is there literature about taking code in another language and proving it in lean

Aeneas is the main tool

It translates Rust programs to several proof assistants, including Lean

First presented at ICFP 2022

https://github.com/AeneasVerif/aeneas

Clift, inspired by auto corres2

https://github.com/eisbaw/Clift

### Research: see if anyone has done something similar (translation from assembly into something verifiable?)

Verifying web assembly in lean4:

https://neurips.cc/virtual/2026/171445

https://openreview.net/pdf?id=keeDbftf94

(for a compiled module but since WASM is intermediary this works)

-> no code but paper is detailed, I got AI to review it and it said it was complete


## Points to Bring Up

### Pipeline should be changed?

No. Still high level -> WASM -> Franework

### Still required to do this project

Use unbounded mode, not w-bit mode

Use a memory layout that doesn't add log factors

Implement the algorithm honestly

Match the paper's cost model (same caveat as before)

### What is next?

Architecture, how the cost model object looks in lean4

## Notes

We haven't been specific about what things will look like on the lean side at the end

E.g. maybe we could have functional equivalent of the lean code

    - this is very hard, and we don't know if this is possible 

There is also the simpler interpretation where everything is purely symbolic and we have these instructions and operations that map to a cost

## TODOs

Tentatively have a POC of the mapping from WASM into lean model *symbolically*

Done statement:

have a list of instructions

Can write a basic wasm procedure (10 commands)

Script able to map into cost model

ALTERNATIVELY

If the above is bottlenecked on the lean side because there are too many dependencies

Then just architect the lean side and draw some architecture diagrams