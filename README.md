# Bewijs van de abc-formule

[![Lean-controle](https://github.com/edwarddijkstra/abc-formule-bewijs-en-paper/actions/workflows/lean.yml/badge.svg)](https://github.com/edwarddijkstra/abc-formule-bewijs-en-paper/actions/workflows/lean.yml)

Een bewijs van de abc-formule, op papier en formeel gecontroleerd met Lean 4.

- `main.tex`: het bewijs in LaTeX (kwadraatafsplitsen, drie gevallen voor de discriminant).
- `abc.lean`: hetzelfde bewijs in Lean 4 met Mathlib.

## Controle

Bij elke commit bouwt GitHub `abc.lean` met Lean. Een groen vinkje betekent
dat Lean het bewijs zonder fouten heeft geaccepteerd.

Zelf controleren kan met:

```
lake exe cache get
lake build
```
