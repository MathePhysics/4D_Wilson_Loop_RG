module

public import CoreLean.KindsBlockNorm
public import CoreLean.DataKindBlockNorm
public import CoreLean.DW2a
public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient
public import CoreLean.WilsonLoop.Core.ParameterFamilySource
public import CoreLean.WilsonLoop.Core.SeqDomSeparation
public import CoreLean.WilsonLoop.Core.WalkParameters

/-!
# The terms of the operators with parameters

The families `ParameterFamilies` record the conclusions of Core `prop:parameter-field`.  This file
adds the conditions on their terms, and derives from them that the three series converge and that
the functions with parameters vanish near the boundary of `Z(σ)`.

## Main definitions

* `ParameterFamilies.HasWalkTerms`: the families of `H`, `H₀` and `G̃` are families of walk terms
  (Core `def:walk-expansion`), the terms of which vanish off the first cube `□̃⁰` of their walk.
* `ParameterFamilies.core`: the union of the first cubes `□̃⁰` of the walks in `Y(σ)`.

## Main statements

* `ParameterFamilies.HasWalkTerms.summable_lift`, `summable_lift₀`, `summable_green`: the series of
  `H(s)`, `H₀(s)` and `G̃(s)` converge.
* `ParameterFamilies.HasWalkTerms.solutionAt_mem_coreForms`: the function `𝓗(s; 𝔟)` vanishes off the
  core.  The set `Z(σ)` contains the cubes `□̃⁴` of the same walks, so the function vanishes near
  the boundary of `Z(σ)`.

## Implementation notes

* Upstream's `parameter_field` states the conditions of `HasWalkTerms` for its families, in the
  conclusions (i) for `H`, `H₀` and `G̃`.

## References

* Core `def:walk-expansion`, `lem:walk-expansion-parameters`, `def:parameter-operators`,
  `prop:parameter-field`(i).
* Supplement `lem:two-run-parameter-operators`, `prop:two-run-parameter-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The series of an operator with parameters converges** (Core
`lem:walk-expansion-parameters`(i)), for every family of walk terms: `IsFamily.summable_opParam`
for the family of upstream's `IsWalkFamily`. -/
theorem _root_.CoreLean.WalkFamilies.IsWalkFamily.summable_opParam {S : SeqDom}
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    {G : GaugeGroup N} {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} {I : Type}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) {m n : ℕ}
    {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ}
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (hdef : ParamDefined m n Yc 𝔔 ω s Y Φ) (f : E₁) :
    Summable fun ι ↦ walkParam m n Yc s (ω ι) • K ι Φ f :=
  WalkTermFamily.IsFamily.summable_opParam (F := ⟨I, ω, b, K⟩) h hκ₁ hκ₂ hsep hδ hdef f

namespace ParameterFamilies

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

section Defs

variable (E : ParameterFamilies T hG m n κ)

/-- **The families of `H`, `H₀` and `G̃` are families of walk terms** (Core `def:walk-expansion`,
`prop:parameter-field`(i)), the first cube of each walk has the radius `0`, and each term vanishes
off its first cube `□̃⁰`.  For `G̃` the bounds (W1)-(W3) are `ParameterFamilies.famT`.  Upstream's
`parameter_field` gives these conditions for its families. -/
structure HasWalkTerms : Prop where
  /-- The rate of the families is nonnegative. -/
  rate_nonneg : 0 ≤ E.δ
  /-- The separation of Core `lem:walk-expansion-parameters`. -/
  sep : 27 * ((20 + 2 * E.RW) * T.L) ≤ T.R
  /-- The block size of the walks is at least `L³`, as in `ParameterFamilies.ReadsCurrent`. -/
  three_le : 3 ≤ T.mM
  /-- The terms of `H` are walk terms. -/
  lift : ∃ b, IsWalkFamily G (dataKind T) (fieldKind1 E.β)
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) E.B (-1) E.δ E.ωH b E.KH
  /-- The terms of `H₀` are walk terms. -/
  lift₀ : ∃ b, IsWalkFamily G (dataKind T) (fieldKind1 E.β)
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) E.B (-1) E.δ E.ω₀ b E.K₀
  /-- The first radius of the walks of `H` is `0`. -/
  first_lift : ∀ i, (E.ωH i).first.2 = 0
  /-- The first radius of the walks of `H₀` is `0`. -/
  first_lift₀ : ∀ i, (E.ω₀ i).first.2 = 0
  /-- The first radius of the walks of `G̃` is `0`. -/
  first_green : ∀ i, (E.ωT i).first.2 = 0
  /-- The last radius of the walks of `G̃` is `0`. -/
  last_green : ∀ i, (E.ωT i).last.2 = 0
  /-- The terms of `H` read the data at the bonds which begin in the last cube. -/
  reads_lift : ∀ i Φ (f f' : LBond T → Mat),
    (∀ c, cm c ∈ enl (E.ωH i).last.1 0 → f c = f' c) → E.KH i Φ f = E.KH i Φ f'
  /-- The terms of `H₀` read the data at the bonds which begin in the last cube. -/
  reads_lift₀ : ∀ i Φ (f f' : LBond T → Mat),
    (∀ c, cm c ∈ enl (E.ω₀ i).last.1 0 → f c = f' c) → E.K₀ i Φ f = E.K₀ i Φ f'
  /-- The terms of `H` vanish off their first cube. -/
  lift_eq_zero : ∀ i Φ f μ x, x ∉ enl (E.ωH i).first.1 0 → E.KH i Φ f μ x = 0
  /-- The terms of `H₀` vanish off their first cube. -/
  lift₀_eq_zero : ∀ i Φ f μ x, x ∉ enl (E.ω₀ i).first.1 0 → E.K₀ i Φ f μ x = 0
  /-- The terms of `G̃` vanish off their first cube. -/
  green_eq_zero : ∀ i Φ f μ x, x ∉ enl (E.ωT i).first.1 0 → E.KT i Φ f μ x = 0

/-- The walks of the three families. -/
def walks : Set (RWalk E.hD E.RW) := Set.range E.ωH ∪ Set.range E.ω₀ ∪ Set.range E.ωT

variable (Yc : Set (Tor (ellT T.L T.mT))) (σ : Finset (Tor (ellT T.L T.mT)))

/-- **The core of `Z(σ)`**: the sites of the first cubes `□̃⁰` of the walks `ω` of the families with
`X(ω) ⊆ Y(σ)`.  The set `Z(σ)` contains the cubes `□̃⁴`. -/
def core : Set (Site (SequenceAverages.N0 T)) :=
  {x | ∃ ω ∈ E.walks, ω.X ⊆ YSigma (S := T) m n Yc σ ∧ x ∈ enl ω.first.1 0}

/-- The forms on `Z(σ)` which vanish off the core. -/
def coreForms : Submodule ℂ (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) where
  carrier := {A | ∀ x ∉ E.core Yc σ, ∀ μ, A.val μ x = 0}
  add_mem' {A B} hA hB x hx μ := by
    simp only [Submodule.coe_add, Pi.add_apply, hA x hx μ, hB x hx μ, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA x hx μ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, hA x hx μ, smul_zero]

end Defs

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

theorem mem_coreForms {A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)} :
    A ∈ E.coreForms Yc σ ↔ ∀ x ∉ E.core Yc σ, ∀ μ, A.val μ x = 0 := Iff.rfl

/-! ### The series converge -/

/-- A walk with a nonvanishing parameter lies in `Y(σ)`, for the parameters `s` on `σ`, zero on the
other cubes (Core `lem:walk-expansion-parameters`(ii)). -/
theorem X_subset_ySigma {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {Ω : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR Ω} {RW : ℕ} {ω : RWalk hD RW}
    (h : walkParam m n Yc (extendParam σ fun c ↦ s c) ω ≠ 0) :
    ω.X ⊆ YSigma (S := T) m n Yc σ :=
  RWalk.X_subset_YSigma (fun _ _ hc ↦ dite_eq_right hc) h

/-- The operators of a family are defined at an admissible quadruple. -/
theorem paramDefined {I : Type} {ω : I → RWalk E.hD E.RW}
    (hΦ : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ) Φ) :
    ParamDefined m n Yc (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) ω
      (extendParam σ fun c ↦ s c) (YSigma (S := T) m n Yc σ) Φ :=
  ⟨hΦ, fun _ h ↦ X_subset_ySigma h⟩

theorem HasWalkTerms.le_RM (h : E.HasWalkTerms) : T.L ≤ T.R * T.L ^ T.mM := by
  have h₁ := h.sep
  have h₂ : 0 < T.L ^ T.mM := Nat.pow_pos T.Lpos
  nlinarith

/-- The walk parameters give the separation for Core `eq:minimiser-transpose`
(Supplement `prop:two-run-gradients`). -/
theorem HasWalkTerms.eight_mul_sq_le_RM (h : E.HasWalkTerms) :
    8 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
  have hm : 2 ≤ T.mM := by have := h.three_le; omega
  have hR : 8 ≤ T.R := by have := T.Lpos; have := E.hR; omega
  exact_mod_cast T.eight_mul_sq_le_RM hm hR

section Summable

variable (h : E.HasWalkTerms) (hΦ : WalkFamilies.Admissible E.hD E.RW
  (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ) Φ)
include h hΦ

/-- **The series of `H(s)` converges** (Core `lem:walk-expansion-parameters`(i)). -/
theorem HasWalkTerms.summable_lift (f : LBond T → Mat) :
    Summable fun i ↦ walkParam m n Yc (extendParam σ fun c ↦ s c) (E.ωH i) • E.KH i Φ f :=
  let ⟨_, hb⟩ := h.lift
  hb.summable_opParam (dataKind_isBlockNorm T h.le_RM) (fieldKind1_isBlockNorm _) h.sep
    h.rate_nonneg (paramDefined hΦ) f

/-- **The series of `H₀(s)` converges** (Core `lem:walk-expansion-parameters`(i)). -/
theorem HasWalkTerms.summable_lift₀ (f : LBond T → Mat) :
    Summable fun i ↦ walkParam m n Yc (extendParam σ fun c ↦ s c) (E.ω₀ i) • E.K₀ i Φ f :=
  let ⟨_, hb⟩ := h.lift₀
  hb.summable_opParam (dataKind_isBlockNorm T h.le_RM) (fieldKind1_isBlockNorm _) h.sep
    h.rate_nonneg (paramDefined hΦ) f

/-- **The series of `G̃(s)` converges** (Core `lem:walk-expansion-parameters`(i)). -/
theorem HasWalkTerms.summable_green (f : Form2 N (SequenceAverages.N0 T) ×
    Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) :
    Summable fun i ↦ walkParam m n Yc (extendParam σ fun c ↦ s c) (E.ωT i) • E.KT i Φ f :=
  E.famT.summable_opParam (divKind_isBlockNorm _) (fieldKind1_isBlockNorm _) h.sep
    h.rate_nonneg (paramDefined hΦ) f

end Summable

/-! ### The values of the operators -/

/-- The operator `H(s)` is the sum of the terms of its family (Core `prop:parameter-field`(ii)). -/
theorem IsDefinedAt.lift_apply (h : E.IsDefinedAt Yc σ s Φ)
    (η : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) :
    ((E.operators Yc σ s Φ).H η).val =
      opParam m n Yc E.ωH E.KH (extendParam σ fun c ↦ s c) Φ (extRows _ η) := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).1.1 η

/-- The operator `H₀(s)` is the sum of the terms of its family (Core
`prop:parameter-field`(ii)). -/
theorem IsDefinedAt.lift₀_apply (h : E.IsDefinedAt Yc σ s Φ)
    (η : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) :
    ((E.operators Yc σ s Φ).H₀ η).val =
      opParam m n Yc E.ω₀ E.K₀ (extendParam σ fun c ↦ s c) Φ (extRows _ η) := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).1.2.1 η

/-- An operator with parameters on data, the terms of which read the last cube, reads the data at
the bonds which begin in `Z(σ)` (Core `prop:parameter-field`(ii)). -/
theorem opParam_congr_rows {I : Type} {ω : I → RWalk E.hD E.RW}
    {K : I → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hK : ∀ i Φ (f f' : LBond T → Mat),
      (∀ c, cm c ∈ enl (ω i).last.1 0 → f c = f' c) → K i Φ f = K i Φ f')
    {f f' : LBond T → Mat} (hf : ∀ c, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → f c = f' c) :
    opParam m n Yc ω K (extendParam σ fun c ↦ s c) Φ f =
      opParam m n Yc ω K (extendParam σ fun c ↦ s c) Φ f' := by
  refine tsum_congr fun i ↦ ?_
  by_cases h0 : walkParam m n Yc (extendParam σ fun c ↦ s c) (ω i) = 0
  · rw [h0, zero_smul, zero_smul]
  refine congrArg _ (hK i Φ f f' fun c hc ↦ hf c ?_)
  have hmem : (ω i).last ∈ (ω i).cubes := List.getLast_mem (ω i).ne
  have hY : enl (ω i).last.1 9 ⊆ YSigma (S := T) m n Yc σ := fun x hx ↦
    X_subset_ySigma h0 (Set.mem_iUnion₂.2 ⟨_, hmem, enl_mono _ (Nat.le_add_left 9 _) hx⟩)
  have := enl4_sub_Z ((ω i).mem _ hmem).1 hY (enl_mono _ (Nat.zero_le 4) hc)
  rwa [Set.mem_preimage, BlockFormDirichlet.LayerBump.ef_initialFine] at this

/-! ### The functions vanish near the boundary of `Z(σ)` -/

/-- An operator with parameters vanishes off the first cubes of its walks in `Y(σ)`. -/
theorem opParam_apply_eq_zero {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {I : Type}
    {ω : I → RWalk E.hD E.RW} (hω : Set.range ω ⊆ E.walks)
    {K : I → Quad T N → E₁ →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hK : ∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) (f : E₁)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∉ E.core Yc σ) (μ : Fin 4) :
    opParam m n Yc ω K (extendParam σ fun c ↦ s c) Φ f μ x = 0 := by
  let p : Submodule ℂ (Form1 N (SequenceAverages.N0 T)) :=
    LinearMap.ker (LinearMap.proj x ∘ₗ LinearMap.proj (φ := fun _ : Fin 4 ↦ _) μ)
  refine (tsum_mem (s := p) p.isClosed_of_finiteDimensional fun i ↦ ?_ :
    opParam m n Yc ω K (extendParam σ fun c ↦ s c) Φ f ∈ p)
  change (walkParam m n Yc (extendParam σ fun c ↦ s c) (ω i) • K i Φ f) μ x = 0
  by_cases h0 : walkParam m n Yc (extendParam σ fun c ↦ s c) (ω i) = 0
  · rw [h0, zero_smul]
    rfl
  · rw [Pi.smul_apply, Pi.smul_apply, hK i Φ f μ x fun h ↦
      hx ⟨ω i, hω ⟨i, rfl⟩, X_subset_ySigma h0, h⟩, smul_zero]

namespace HasWalkTerms

variable (h : E.HasWalkTerms)
include h

/-- **The operators with parameters have values which vanish off the core.** -/
theorem operators_mem_coreForms :
    (∀ ν, (E.operators Yc σ s Φ).H ν ∈ E.coreForms Yc σ) ∧
      (∀ ν, (E.operators Yc σ s Φ).H₀ ν ∈ E.coreForms Yc σ) ∧
      ∀ g, (E.operators Yc σ s Φ).green g ∈ E.coreForms Yc σ := by
  unfold operators paramTripleOps
  split
  · next hex =>
    obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
    refine ⟨fun ν x hx μ ↦ ?_, fun ν x hx μ ↦ ?_, fun g x hx μ ↦ ?_⟩
    · rw [h₁]
      exact opParam_apply_eq_zero (fun _ hi ↦ Or.inl (Or.inl hi)) h.lift_eq_zero _ hx μ
    · rw [h₂]
      exact opParam_apply_eq_zero (fun _ hi ↦ Or.inl (Or.inr hi)) h.lift₀_eq_zero _ hx μ
    · rw [h₃]
      exact opParam_apply_eq_zero (fun _ hi ↦ Or.inr hi) h.green_eq_zero _ hx μ
  · exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _,
      fun _ ↦ Submodule.zero_mem _⟩

/-- **The function `𝓗(s; 𝔟)` with a source term which vanishes off the core vanishes off the
core.** -/
theorem solutionAt_mem_coreForms (𝔟 : LBond T → Mat)
    {𝔣 : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)} (h𝔣 : 𝔣 ∈ E.coreForms Yc σ) :
    E.solutionAt Yc σ s Φ 𝔟 𝔣 ∈ E.coreForms Yc σ := by
  obtain ⟨h₁, h₂, h₃⟩ := h.operators_mem_coreForms (Yc := Yc) (σ := σ) (s := s) (Φ := Φ)
  have hF (B : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
      tripleFcan hG _ Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ) E.a₃ E.a₅ B 𝔣 ∈
        E.coreForms Yc σ := by
    unfold tripleFcan
    split
    · next hex =>
      rw [← hex.choose_spec.2, tripleFixedMapCan]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ h𝔣) (h₃ _)) (h₃ _)
    · exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (Submodule.add_mem _ (hF _) (h₂ _)) (h₁ _)

/-- **The function `𝓗(s; 𝔟)` vanishes off the core.** -/
theorem solution_mem_coreForms (𝔟 : LBond T → Mat) :
    E.solution Yc σ s Φ 𝔟 ∈ E.coreForms Yc σ :=
  h.solutionAt_mem_coreForms 𝔟 (h.operators_mem_coreForms.2.2 _)

/-- **The terms of `G̃` read a source through its current**, if they act on currents. -/
theorem readsCurrent (hE : ∃ K' : E.IT → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ]
      Form1 N (SequenceAverages.N0 T),
    (∀ i Φ, E.KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
    ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 T))),
      (∀ μ x, x ∈ enl (E.ωT i).last.1 0 → x ∈ SequenceOperators.bondsOf Ω μ) →
        (K' i Φ).comp (LinearMap.toContinuousLinearMap (SequenceOperators.piF1 hG Ω)) = K' i Φ) :
    E.ReadsCurrent := ⟨h.three_le, h.last_green, hE⟩

/-- The first cube of a walk of the families has the radius `0`. -/
theorem first_eq_zero {ω : RWalk E.hD E.RW} (hω : ω ∈ E.walks) : ω.first.2 = 0 := by
  obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hω
  exacts [h.first_lift i, h.first_lift₀ i, h.first_green i]

/-- **`Z(σ)` contains the cubes `□̃⁴`** of the first cubes of the walks in `Y(σ)`. -/
theorem enl_four_subset {ω : RWalk E.hD E.RW} (hω : ω ∈ E.walks)
    (hX : ω.X ⊆ YSigma (S := T) m n Yc σ) :
    enl ω.first.1 4 ⊆ T.ef ⁻¹' ZSigma E.hD m n Yc σ := by
  simpa only [h.first_eq_zero hω, zero_add] using
    walk_first_enl4_sub_Z ω (h.first_eq_zero hω) hX

end HasWalkTerms

end ParameterFamilies

end CoreLean.WilsonLoop
