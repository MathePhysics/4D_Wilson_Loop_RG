module

public import CoreLean.VW4g1
public import CoreLean.SecondEntry5

@[expose] public section

/-! # `lem:second-entry`, SE6: the `1`-forms of the vertex terms depend on `𝐉` near their cubes only

The last statement of `lem:vertex-walks`(ii) in the core's form: the `1`-form of every term of the family of (ii),
at quadruples with the same configuration in `G^c` and antisymmetric `2`-forms, is the same once the second entries
`𝐉` agree at the bonds `(μ, x)` with `x` or `x + e_μ` in `□̃⁰` for the cubes `□` of the walk of the term
(`VxRelLoc`, `vw_ii_local`). The terms of one cube read `𝐉` through `θ(0, h_□²λ)`, `θ(h_□²A, 0)` and `m(h_□²λ)`
(`thL_eq_loc`, `thA_eq_loc`, `fSource_MopL`), and `h_□` vanishes off `□̃⁰` (`hhL_eq_zero`, `hhA_eq_zero`).
-/

open Set Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **Two quadruples related near a set `Z`**: the same configuration, in `G^c`, antisymmetric `2`-forms, and the same
second entry at the bonds `(μ, x)` with `x ∈ Z` or `x + e_μ ∈ Z`. -/
def VxRelLoc (G : GaugeGroup N) (Z : Set (Site (SequenceAverages.N0 S))) (Φ Φ' : Quad S N) : Prop :=
  Φ.U = Φ'.U ∧ (∀ μ x, (x ∈ Z ∨ x + unit _ μ ∈ Z) → Φ.J μ x = Φ'.J μ x) ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) ∧ ∀ μ x, Φ.U μ x ∈ G.complexified

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The summands of the index `(ω, □, ι)`** are the same at two quadruples whose `θ(0, h_□²λ)` agree. -/
theorem thL_eq_loc {IT IQ : Type} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) (hh : IQ → F0 → F0)
    {K2 : IT → Quad S N → F0 →L[ℂ] E3} {K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3}
    {K4 : IT → Quad S N → E3 →L[ℂ] E3} {KX0 : IQ → Quad S N → F0 →L[ℂ] F0}
    {KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0} {KN : IQ → Quad S N → F0 →L[ℂ] E3}
    (h2 : ∀ j Φ f, K2 j Φ f = (0, aC S ^ 2 • W j Φ.U f, 0))
    (h3 : ∀ μ j Φ f, K3 μ j Φ f = (0, aC S • W j Φ.U (DbwL S Φ.U μ f), 0))
    (h4 : ∀ j Φ s, K4 j Φ s = (0, W j Φ.U (Lap 1 Φ.U s.2.1), 0))
    (hX0 : ∀ q Φ l, KX0 q Φ l = piL hG S ((1 / 2 : ℂ) • k0V (aC S) Φ.U 0 (hh q l) Φ.K Φ.ψ Φ.p))
    (hXm : ∀ μ q Φ l, KXm μ q Φ l = piL hG S ((1 / 2 : ℂ) • kV (aC S) Φ.U 0 (hh q l) Φ.K Φ.ψ Φ.p μ))
    (hN : ∀ q Φ l, KN q Φ l = (0, piL hG S (fun x => (-(I / 2)) • brk (Φ.ψ x) (hh q l x)), 0))
    (j : IT) (q : IQ) (Φ Φ₂ : Quad S N) (hU : Φ.U = Φ₂.U) (hc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hK : ∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) (hK₂ : ∀ μ ν x, Φ₂.K ν μ x = -Φ₂.K μ ν x) (l : F0)
    (hθ : thetaJ (aC S) Φ.U Φ.J 0 (hh q l) = thetaJ (aC S) Φ.U Φ₂.J 0 (hh q l)) :
    K2 j Φ (KX0 q Φ l) + (K3 0 j Φ (KXm 0 q Φ l) + (K3 1 j Φ (KXm 1 q Φ l) + (K3 2 j Φ (KXm 2 q Φ l) +
        K3 3 j Φ (KXm 3 q Φ l)))) + K4 j Φ (KN q Φ l) =
      K2 j Φ₂ (KX0 q Φ₂ l) + (K3 0 j Φ₂ (KXm 0 q Φ₂ l) + (K3 1 j Φ₂ (KXm 1 q Φ₂ l) + (K3 2 j Φ₂ (KXm 2 q Φ₂ l) +
        K3 3 j Φ₂ (KXm 3 q Φ₂ l)))) + K4 j Φ₂ (KN q Φ₂ l) := by
  have e : ∀ Ψ : Quad S N, (∀ μ x, Ψ.U μ x ∈ G.complexified) → (∀ μ ν x, Ψ.K ν μ x = -Ψ.K μ ν x) →
      K2 j Ψ (KX0 q Ψ l) + (K3 0 j Ψ (KXm 0 q Ψ l) + (K3 1 j Ψ (KXm 1 q Ψ l) + (K3 2 j Ψ (KXm 2 q Ψ l) +
        K3 3 j Ψ (KXm 3 q Ψ l)))) + K4 j Ψ (KN q Ψ l) =
      ((0 : Form2 N (SequenceAverages.N0 S)), aC S ^ 2 • W j Ψ.U (piL hG S ((1 / 2 : ℂ) •
        thetaJ (aC S) Ψ.U Ψ.J 0 (hh q l))), (0 : F1)) := by
    intro Ψ hcΨ hKΨ
    simp only [h2, h3, h4, hX0, hXm, hN]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp only [Prod.snd_add, Prod.fst_add]
      exact theta_sum hG Ψ.U hcΨ Ψ.K hKΨ Ψ.ψ Ψ.p (W j Ψ.U) (hh q l)
    · simp
  rw [e Φ hc hK, e Φ₂ (hU ▸ hc) hK₂, ← hU, hθ]

/-- **The summands of the index `(ω, □)`** are the same at two quadruples whose `θ(h_□²A, 0)` agree. -/
theorem thA_eq_loc {IT IQ : Type} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    (hh : IQ → F1 → F1)
    {K2 : IT → Quad S N → F0 →L[ℂ] E3} {K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3}
    {KA0 : IQ → Quad S N → F1 →L[ℂ] F0} {KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0}
    (h2 : ∀ j Φ f, K2 j Φ f = (0, aC S ^ 2 • W j Φ.U f, 0))
    (h3 : ∀ μ j Φ f, K3 μ j Φ f = (0, aC S • W j Φ.U (DbwL S Φ.U μ f), 0))
    (hA0 : ∀ q Φ A, KA0 q Φ A = piL hG S ((1 / 2 : ℂ) • k0V (aC S) Φ.U (hh q A) 0 Φ.K Φ.ψ Φ.p))
    (hAm : ∀ μ q Φ A, KAm μ q Φ A = piL hG S ((1 / 2 : ℂ) • kV (aC S) Φ.U (hh q A) 0 Φ.K Φ.ψ Φ.p μ))
    (j : IT) (q : IQ) (Φ Φ₂ : Quad S N) (hU : Φ.U = Φ₂.U) (hc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hK : ∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) (hK₂ : ∀ μ ν x, Φ₂.K ν μ x = -Φ₂.K μ ν x) (A : F1)
    (hθ : thetaJ (aC S) Φ.U Φ.J (hh q A) 0 = thetaJ (aC S) Φ.U Φ₂.J (hh q A) 0) :
    K2 j Φ (KA0 q Φ A) + (K3 0 j Φ (KAm 0 q Φ A) + (K3 1 j Φ (KAm 1 q Φ A) + (K3 2 j Φ (KAm 2 q Φ A) +
        K3 3 j Φ (KAm 3 q Φ A)))) =
      K2 j Φ₂ (KA0 q Φ₂ A) + (K3 0 j Φ₂ (KAm 0 q Φ₂ A) + (K3 1 j Φ₂ (KAm 1 q Φ₂ A) + (K3 2 j Φ₂ (KAm 2 q Φ₂ A) +
        K3 3 j Φ₂ (KAm 3 q Φ₂ A)))) := by
  have e : ∀ Ψ : Quad S N, (∀ μ x, Ψ.U μ x ∈ G.complexified) → (∀ μ ν x, Ψ.K ν μ x = -Ψ.K μ ν x) →
      K2 j Ψ (KA0 q Ψ A) + (K3 0 j Ψ (KAm 0 q Ψ A) + (K3 1 j Ψ (KAm 1 q Ψ A) + (K3 2 j Ψ (KAm 2 q Ψ A) +
        K3 3 j Ψ (KAm 3 q Ψ A)))) =
      ((0 : Form2 N (SequenceAverages.N0 S)), aC S ^ 2 • W j Ψ.U (piL hG S ((1 / 2 : ℂ) •
        thetaJ (aC S) Ψ.U Ψ.J (hh q A) 0)), (0 : F1)) := by
    intro Ψ hcΨ hKΨ
    simp only [h2, h3, hA0, hAm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp only [Prod.snd_add, Prod.fst_add]
      exact theta_sumA hG Ψ.U hcΨ Ψ.K hKΨ Ψ.ψ Ψ.p (W j Ψ.U) (hh q A)
    · simp
  rw [e Φ hc hK, e Φ₂ (hU ▸ hc) hK₂, ← hU, hθ]

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)]

omit [NeZero N] in
/-- `h_□²λ` vanishes off `□̃⁰`. -/
lemma hhL_eq_zero (q : Cube S hM hR) (l : F0) {x : Site (SequenceAverages.N0 S)} (hx : x ∉ enl q 0) :
    hhL hD q l x = 0 := by
  simp only [hhL, hCDir, LinearMap.coe_mk, AddHom.coe_mk, hWDir_zero_of_not_mem0 hD hx]
  simp

omit [NeZero N] in
/-- `h_□²A` vanishes off `□̃⁰`. -/
lemma hhA_eq_zero (q : Cube S hM hR) (A : F1) (ν : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∉ enl q 0) : hhA hD q A ν x = 0 := by
  simp only [hhA, hCDir, LinearMap.coe_mk, AddHom.coe_mk, hWDir_zero_of_not_mem0 hD hx]
  simp

/-- **`lem:vertex-walks`(ii), the last statement, locally**: the `1`-forms of a term of the family of (ii) at two
quadruples with the same configuration are equal when they are related near `□̃⁰` for the cubes `□` of the walk. -/
theorem vw_ii_local {RW : ℕ} {IΛ : Type} {ωΛ : IΛ → RWalk hD RW} (KΛ : IΛ → Quad S N → F1 →L[ℂ] F0)
    (hΛU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KΛ ι Φ = KΛ ι Φ₂)
    {ωQ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {IT : Type} {ωT : IT → RWalk hD RW} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    {IP : Type} {ωP : IP → RWalk hD RW} (KP : IP → Quad S N → F0 →L[ℂ] F0)
    (hPU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KP ι Φ = KP ι Φ₂)
    (ι : vwgI ωΛ ωQ ωT ωP) (Φ Φ₂ : Quad S N) (hU : Φ.U = Φ₂.U)
    (hRel : ∀ q, (ωQ q).X ⊆ (vwgW ωΛ ωQ ωT ωP ι).X → VxRelLoc G (enl q.1 0) Φ Φ₂) (A : F1) :
    fSource Φ.U ((vwiiK hG hD (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ W KP) ι Φ A) =
      fSource Φ.U ((vwiiK hG hD (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ W KP) ι Φ₂ A) := by
  refine vwgK_fSource_local (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ _ _ _ _ _ _ _ _ _ _ _ KP
    (fun q => VxRelLoc G (enl q.1 0)) hΛU hPU (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ ?_ ι Φ Φ₂ hU
    hRel A
  · intro q Φ Φ₂ hRq l
    rw [fSource_MopL hD q.1 Φ l, hRq.1, fSource_MopL hD q.1 Φ₂ l]
    refine congrArg ((1 / 2 : ℂ) • ·) (mVert_congr_l (aC S) Φ₂.U _ fun μ x hx => hRq.2.1 μ x ?_)
    rcases hx with hx | hx
    · exact Or.inl (by by_contra h; exact hx (hhL_eq_zero q.1 l h))
    · exact Or.inr (by by_contra h; exact hx (hhL_eq_zero q.1 l h))
  · intro j q Φ Φ₂ hRq l
    refine thL_eq_loc hG W (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => hhL hD q.1)
      (K2 := fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U)))
      (K3 := fun μ j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ)))
      (K4 := fun j Φ => (embC ((LinearMap.toContinuousLinearMap (W j Φ.U)).comp
        (LinearMap.toContinuousLinearMap (LapM Φ.U)))).comp psiC)
      (KX0 := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
        (piL hG S).comp (LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)))
      (KXm := fun μ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
        (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)))
      (KN := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
        LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ (-(I / 2))))
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun q Φ l => NpL_apply hG hD q.1 Φ _ l) j q Φ Φ₂ hRq.1 hRq.2.2.2.2 hRq.2.2.1 hRq.2.2.2.1 l ?_
    refine thetaJ_congr_l (aC S) Φ.U _ fun μ x hx => hRq.2.1 μ x ?_
    rcases hx with hx | hx
    · exact Or.inl (by by_contra h; exact hx (hhL_eq_zero q.1 l h))
    · exact Or.inr (by by_contra h; exact hx (hhL_eq_zero q.1 l h))
  · intro j q Φ Φ₂ hRq A
    refine thA_eq_loc hG W (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => hhA hD q.1)
      (K2 := fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S ^ 2 • W j Φ.U)))
      (K3 := fun μ j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ)))
      (KA0 := fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
        (piL hG S).comp (LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)))
      (KAm := fun μ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
        (piL hG S).comp (LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)))
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      j q Φ Φ₂ hRq.1 hRq.2.2.2.2 hRq.2.2.1 hRq.2.2.2.1 A ?_
    refine thetaJ_congr_A (aC S) Φ.U _ fun μ x hx => hRq.2.1 μ x (Or.inl ?_)
    by_contra h
    exact hx (hhA_eq_zero q.1 A μ h)

end WalkFamilies
end CoreLean
