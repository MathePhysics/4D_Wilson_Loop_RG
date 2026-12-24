module

public import CoreLean.UnitLatticeStatements
public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.PairSpace
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

@[expose] public section

/-!
# Configurations small on a set of the torus, and the gauges of the boxes of the covering space

The hypothesis of `lem:unit-local-field` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) is that
the configuration `e^{i A''} U₀` is small on a cube `□̃⁹` of the walks (`def:walk-cubes`(iv),
`eq:cube-setting`): `U₀` has a gauge `U₀^v = e^{iA}` on the bonds of the cube, and
`a_j ‖A‖ + a_j² ‖∇A‖ ≤ α`, `a_j ‖A''‖ + a_j² ‖∇_{U₀} A''‖ ≤ α₁` there.  Upstream states it as
`RetainedUnit.SmallWith`, on its sequences of domains, with the scale `L^j` in the units `a₀ = 1`.
This file states the same condition on any lattice and at any scale (`IsSmallOn`), so that it can
be proved where the data live and moved to upstream's lattice along an equality of sizes
(`IsSmallOn.cast`), and builds its first half from a gauge on a box of the covering space
(`def:pair-space`(i)): a gauge on a box descends to the sites of the torus whose lifts lie in the
box, as long as the lift carries their bonds to bonds (`HasGaugeOn.descend`; the Core, proof of
`lem:space-admissible`, "The real part": "we carry `v` and `A` from `Q` to `□̃^{r+9}` by the
covering map").

## Main definitions

* `CoreLean.WilsonLoop.IsSmallOn G s Q U₀ A'' α α₁`: `e^{iA''} U₀` is small on the bonds of `Q`
  with the numbers `(α, α₁)` at the scale `s`.

## Main statements

* `CoreLean.WilsonLoop.smallWith_iff_isSmallOn`: upstream's `SmallWith` is `IsSmallOn` at the
  scale `L^j`.
* `CoreLean.WilsonLoop.IsSmallOn.mono`, `CoreLean.WilsonLoop.IsSmallOn.cast`: the condition holds
  on smaller sets with larger numbers, and along an equality of sizes.
* `CoreLean.WilsonLoop.IsSmallOn.of_bounds`: the condition from separate bounds on the values and
  the differences of the two forms.
* `CoreLean.WilsonLoop.HasGaugeOn.descend`: a gauge on a box of the covering space descends to
  the sites of the torus whose lifts lie in the box, the lift carrying their bonds to bonds.

## References

* Core, `def:walk-cubes`(iv), `eq:cube-setting`, `lem:unit-local-field`, `def:pair-space`(i),
  `lem:space-admissible`.
-/

open scoped Matrix.Norms.L2Operator

open Complex

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open LatticePaths

/-! ### Configurations small on a set -/

/-- **The configuration `e^{i A''} U₀` is small on the bonds of `Q`** with the numbers `(α, α₁)` at
the scale `s` (Core, `def:walk-cubes`(iv), `eq:cube-setting`, with the scale `s = a_j / a₀` and the
forms in the units `a₀`): there are a gauge transformation `v` with values in `G` and a form `A`
with values in `𝔤` with `U₀^v = e^{iA}` on the bonds of `Q`, `A''` has its values in `𝔤^c`, and at
every site `x` of `Q` the value and the differences formed with bonds of `Q` satisfy
`s ‖A‖ + s² ‖∇A‖ ≤ α` and `s ‖A''‖ + s² ‖∇_{U₀} A''‖ ≤ α₁`, and the values alone the same.  It is
upstream's `RetainedUnit.SmallWith` on any lattice (`smallWith_iff_isSmallOn`). -/
def IsSmallOn (G : GaugeGroup N) (s : ℝ) (Q : Set (Site n)) (U₀ : Config N n) (A'' : Form1 N n)
    (α α₁ : ℝ) : Prop :=
  ∃ (A : Fin 4 → Site n → Mat) (v : Site n → GLN),
    (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧ (∀ μ x, A'' μ x ∈ G.lieC) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U₀.gauge v μ x = expU (I • A μ x)) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → s * ‖A μ x‖ ≤ α ∧ s * ‖A'' μ x‖ ≤ α₁) ∧
    (∀ μ μ' ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ' ∈ Q →
      x + unit _ μ' + unit _ ν ∈ Q →
      s * ‖A μ x‖ + s ^ 2 * ‖A ν (x + unit _ μ') - A ν x‖ ≤ α ∧
      s * ‖A'' μ x‖ + s ^ 2 * ‖Ad (U₀ μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ ≤ α₁)

/-- **Upstream's `SmallWith` is `IsSmallOn` at the scale `L^j`.**  The equivalence is
definitional (`Iff.rfl`), so the build catches any change of upstream's definition. -/
theorem smallWith_iff_isSmallOn {G : GaugeGroup N} {S : Lattices.SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U₀ : Config N (SequenceAverages.N0 S)}
    {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ} :
    RetainedUnit.SmallWith G S j Q U₀ A'' α α₁ ↔ IsSmallOn G ((S.L : ℝ) ^ j) Q U₀ A'' α α₁ :=
  Iff.rfl

namespace IsSmallOn

variable {G : GaugeGroup N} {s α α₁ α' α₁' : ℝ} {Q Q' : Set (Site n)} {U₀ : Config N n}
  {A'' : Form1 N n}

/-- The condition holds on smaller sets, with larger numbers. -/
theorem mono (h : IsSmallOn G s Q U₀ A'' α α₁) (hQ : Q' ⊆ Q) (hα : α ≤ α') (hα₁ : α₁ ≤ α₁') :
    IsSmallOn G s Q' U₀ A'' α' α₁' := by
  obtain ⟨A, v, hv, hA, hA'', hg, hb, hd⟩ := h
  refine ⟨A, v, hv, hA, hA'', fun μ x hx hx' ↦ hg μ x (hQ hx) (hQ hx'), fun μ x hx hx' ↦ ?_,
    fun μ μ' ν x h₀ h₁ h₂ h₃ h₄ ↦ ?_⟩
  · exact ⟨(hb μ x (hQ hx) (hQ hx')).1.trans hα, (hb μ x (hQ hx) (hQ hx')).2.trans hα₁⟩
  · have := hd μ μ' ν x (hQ h₀) (hQ h₁) (hQ h₂) (hQ h₃) (hQ h₄)
    exact ⟨this.1.trans hα, this.2.trans hα₁⟩

/-- **The condition along an equality of sizes**: transported to the lattice with `n' = n` sites
per side, the configuration and the form are small on the transported set. -/
theorem cast {n' : ℕ} (h : n = n') (hs : IsSmallOn G s Q U₀ A'' α α₁) :
    IsSmallOn G s {x | x.cast h.symm ∈ Q} (U₀.cast h) (A''.cast h) α α₁ := by
  subst h
  exact hs

/-- **The condition from separate bounds** on the values and the differences of the two forms:
`s ‖A‖ ≤ r₀`, `s² ‖∇A‖ ≤ r₀'`, `s ‖A''‖ ≤ r₁`, `s² ‖∇_{U₀} A''‖ ≤ r₁'` on `Q`, with
`r₀ + r₀' ≤ α` and `r₁ + r₁' ≤ α₁`. -/
theorem of_bounds {A : Fin 4 → Site n → Mat} {v : Site n → GLN} {r₀ r₀' r₁ r₁' : ℝ}
    (hv : ∀ x, v x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lie) (hA'' : ∀ μ x, A'' μ x ∈ G.lieC)
    (hg : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U₀.gauge v μ x = expU (I • A μ x))
    (hb : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → s * ‖A μ x‖ ≤ r₀ ∧ s * ‖A'' μ x‖ ≤ r₁)
    (hd : ∀ μ ν x, x ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
      s ^ 2 * ‖A ν (x + unit _ μ) - A ν x‖ ≤ r₀' ∧
      s ^ 2 * ‖Ad (U₀ μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤ r₁')
    (h₀' : 0 ≤ r₀') (h₁' : 0 ≤ r₁') (hα : r₀ + r₀' ≤ α) (hα₁ : r₁ + r₁' ≤ α₁) :
    IsSmallOn G s Q U₀ A'' α α₁ := by
  refine ⟨A, v, hv, hA, hA'', hg, fun μ x hx hx' ↦ ?_, fun μ μ' ν x h₀ h₁ h₂ h₃ h₄ ↦ ?_⟩
  · exact ⟨(hb μ x hx hx').1.trans (by linarith), (hb μ x hx hx').2.trans (by linarith)⟩
  · have hb' := hb μ x h₀ h₁
    have hd' := hd μ' ν x h₀ h₂ h₃ h₄
    exact ⟨(add_le_add hb'.1 hd'.1).trans hα, (add_le_add hb'.2 hd'.2).trans hα₁⟩

end IsSmallOn

/-! ### The gauges of the boxes of the covering space on the torus -/

namespace HasGaugeOn

variable {G : GaugeGroup N} {a s r : ℝ} {U : Config N n} {D : Set (Fin 4 → ℤ)}

open Classical in
/-- **A gauge on a box of the covering space descends to the torus** (Core, the proof of
`lem:space-admissible`, "The real part": "we carry `v` and `A` from `Q` to `□̃^{r+9}` by the
covering map"): if a lift `ℓ` of the sites of `Q` to the covering space (`ofs 0 (ℓ x) = x`, e.g.
`liftNear y`) takes them into `D` and carries the bonds of `Q` to bonds, the gauge
`U^v = e^{i a A}` on `D` gives a gauge transformation of the torus with values in `G` and a form
with values in `𝔤` with `U^v = e^{i a A}` on the bonds of `Q` and the same bounds there. -/
theorem descend (h : HasGaugeOn G a U D s r) {Q : Set (Site n)} {ℓ : Site n → Fin 4 → ℤ}
    (hℓ : ∀ x ∈ Q, ofs 0 (ℓ x) = x) (hQ : ∀ x ∈ Q, ℓ x ∈ D)
    (hQb : ∀ x ∈ Q, ∀ μ, x + unit n μ ∈ Q → ℓ (x + unit n μ) = ℓ x + Pi.single μ 1) :
    ∃ (v : Site n → GLN) (A : Fin 4 → Site n → Mat),
      (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ μ x, x ∈ Q → x + unit n μ ∈ Q →
        U.gauge v μ x = expU ((I * a) • A μ x) ∧ s * ‖A μ x‖ ≤ r) ∧
      ∀ μ ν x, x ∈ Q → x + unit n ν ∈ Q → x + unit n μ ∈ Q → x + unit n μ + unit n ν ∈ Q →
        s ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (x + unit n μ) - A ν x)‖ ≤ r := by
  obtain ⟨w, B, hB, hdB⟩ := h
  -- the form at the bonds of `Q`, read at the lift of their first end
  have hB' {μ x} (hx : x ∈ Q) (hx' : x + unit n μ ∈ Q) :=
    hB μ (ℓ x) (hQ x hx) (hQb x hx μ hx' ▸ hQ _ hx')
  refine ⟨fun x ↦ w (ℓ x), fun μ x ↦ if x ∈ Q ∧ x + unit n μ ∈ Q then
    B μ (ℓ x) else 0, fun x ↦ (w _).2, fun μ x ↦ ?_, fun μ x hx hx' ↦ ?_,
    fun μ ν x h₀ h₁ h₂ h₃ ↦ ?_⟩
  · beta_reduce
    split_ifs with hx
    exacts [(hB' hx.1 hx.2).1, G.zero_mem_lie]
  · simp only [hx, hx', and_self, ↓reduceIte]
    rw [Config.gauge, hQb x hx μ hx']
    refine ⟨?_, (hB' hx hx').2.2⟩
    have := (hB' hx hx').2.1
    rwa [hℓ x hx] at this
  · simp only [h₀, h₁, h₂, h₃, and_self, ↓reduceIte]
    rw [hQb x h₀ μ h₂]
    have hz₁ := hQb x h₀ ν h₁ ▸ hQ _ h₁
    have hz₂ := hQb x h₀ μ h₂ ▸ hQ _ h₂
    have hz₃ : ℓ x + Pi.single μ 1 + Pi.single ν 1 ∈ D := by
      rw [← hQb x h₀ μ h₂, ← hQb _ h₂ ν h₃]
      exact hQ _ h₃
    exact hdB μ ν _ (hQ x h₀) hz₁ hz₂ hz₃

end HasGaugeOn

end WilsonLoop

end CoreLean
