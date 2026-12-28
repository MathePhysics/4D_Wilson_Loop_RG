module

public import CoreLean.VW4f2a
public import CoreLean.VW4f3a

@[expose] public section

/-! # `lem:vertex-walks`(ii): the grouped terms depend on `𝐉` only; the sum of the family

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10233–10249). `VxRel Φ Φ'` is the relation of two quadruples with
the same configuration, in `G^c`, the same second entry `𝐉`, and antisymmetric `2`-forms. For the transposed walks in
the form of `lem:transposed-walks`(ii), (iii) and `lem:scalar-walk-expansion`(ii) (`W` the transposed walk
operator) and the terms (e), (d) after `π`, the sums of the summands of one index are the same at two related
quadruples (`thL_eq`, `thA_eq`, from `theta_sum`, `theta_sumA`). The terms `𝒩'_□` sum to `λ ↦ (0, π(c[ψ, λ]), 0)`
(`sumNp`), which is `𝒩` itself on `λ` with `π[ψ, λ] = [ψ, λ]`; then the operator `vwgOp` of the grouped family is
`vwiiOp` with `c₃ = c₄ = 1` on `A` (`vwgOp_eq_vwiiOp`).
* `VxRel`, `thL_eq`, `thA_eq`, `NpfullL`, `sumNp`, `vwgOp_eq_vwiiOp`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- Two quadruples with the same configuration in `G^c`, the same `𝐉`, and antisymmetric `2`-forms. -/
def VxRel (G : GaugeGroup N) (Φ Φ' : Quad S N) : Prop :=
  Φ.U = Φ'.U ∧ Φ.J = Φ'.J ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) ∧
    ∀ μ x, Φ.U μ x ∈ G.complexified

/-- **The summands of the index `(ω, □, ι)`** are the same at two related quadruples. -/
theorem thL_eq {IT IQ : Type} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) (hh : IQ → F0 → F0)
    {K2 : IT → Quad S N → F0 →L[ℂ] E3} {K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3}
    {K4 : IT → Quad S N → E3 →L[ℂ] E3} {KX0 : IQ → Quad S N → F0 →L[ℂ] F0}
    {KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0} {KN : IQ → Quad S N → F0 →L[ℂ] E3}
    (h2 : ∀ j Φ f, K2 j Φ f = (0, aC S ^ 2 • W j Φ.U f, 0))
    (h3 : ∀ μ j Φ f, K3 μ j Φ f = (0, aC S • W j Φ.U (DbwL S Φ.U μ f), 0))
    (h4 : ∀ j Φ s, K4 j Φ s = (0, W j Φ.U (Lap 1 Φ.U s.2.1), 0))
    (hX0 : ∀ q Φ l, KX0 q Φ l = piL hG S ((1 / 2 : ℂ) • k0V (aC S) Φ.U 0 (hh q l) Φ.K Φ.ψ Φ.p))
    (hXm : ∀ μ q Φ l, KXm μ q Φ l = piL hG S ((1 / 2 : ℂ) • kV (aC S) Φ.U 0 (hh q l) Φ.K Φ.ψ Φ.p μ))
    (hN : ∀ q Φ l, KN q Φ l = (0, piL hG S (fun x => (-(I / 2)) • brk (Φ.ψ x) (hh q l x)), 0))
    (j : IT) (q : IQ) (Φ Φ₂ : Quad S N) (hR : VxRel G Φ Φ₂) (l : F0) :
    K2 j Φ (KX0 q Φ l) + (K3 0 j Φ (KXm 0 q Φ l) + (K3 1 j Φ (KXm 1 q Φ l) + (K3 2 j Φ (KXm 2 q Φ l) +
        K3 3 j Φ (KXm 3 q Φ l)))) + K4 j Φ (KN q Φ l) =
      K2 j Φ₂ (KX0 q Φ₂ l) + (K3 0 j Φ₂ (KXm 0 q Φ₂ l) + (K3 1 j Φ₂ (KXm 1 q Φ₂ l) + (K3 2 j Φ₂ (KXm 2 q Φ₂ l) +
        K3 3 j Φ₂ (KXm 3 q Φ₂ l)))) + K4 j Φ₂ (KN q Φ₂ l) := by
  obtain ⟨hU, hJ, hK, hK₂, hc⟩ := hR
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
  rw [e Φ hc hK, e Φ₂ (hU ▸ hc) hK₂, hU, hJ]

/-- **The summands of the index `(ω, □)`** are the same at two related quadruples. -/
theorem thA_eq {IT IQ : Type} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    (hh : IQ → F1 → F1)
    {K2 : IT → Quad S N → F0 →L[ℂ] E3} {K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3}
    {KA0 : IQ → Quad S N → F1 →L[ℂ] F0} {KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0}
    (h2 : ∀ j Φ f, K2 j Φ f = (0, aC S ^ 2 • W j Φ.U f, 0))
    (h3 : ∀ μ j Φ f, K3 μ j Φ f = (0, aC S • W j Φ.U (DbwL S Φ.U μ f), 0))
    (hA0 : ∀ q Φ A, KA0 q Φ A = piL hG S ((1 / 2 : ℂ) • k0V (aC S) Φ.U (hh q A) 0 Φ.K Φ.ψ Φ.p))
    (hAm : ∀ μ q Φ A, KAm μ q Φ A = piL hG S ((1 / 2 : ℂ) • kV (aC S) Φ.U (hh q A) 0 Φ.K Φ.ψ Φ.p μ))
    (j : IT) (q : IQ) (Φ Φ₂ : Quad S N) (hR : VxRel G Φ Φ₂) (A : F1) :
    K2 j Φ (KA0 q Φ A) + (K3 0 j Φ (KAm 0 q Φ A) + (K3 1 j Φ (KAm 1 q Φ A) + (K3 2 j Φ (KAm 2 q Φ A) +
        K3 3 j Φ (KAm 3 q Φ A)))) =
      K2 j Φ₂ (KA0 q Φ₂ A) + (K3 0 j Φ₂ (KAm 0 q Φ₂ A) + (K3 1 j Φ₂ (KAm 1 q Φ₂ A) + (K3 2 j Φ₂ (KAm 2 q Φ₂ A) +
        K3 3 j Φ₂ (KAm 3 q Φ₂ A)))) := by
  obtain ⟨hU, hJ, hK, hK₂, hc⟩ := hR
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
  rw [e Φ hc hK, e Φ₂ (hU ▸ hc) hK₂, hU, hJ]


/-- `λ ↦ (0, π(c[ψ, λ]), 0)`. -/
def NpfullL (Φ : Quad S N) (c : ℂ) : F0 →ₗ[ℂ] E3 where
  toFun u := (0, piL hG S (fun x => c • brk (Φ.ψ x) (u x)), 0)
  map_add' u v := by
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, brk_add_right, smul_add]
    rw [show (fun x => c • brk (Φ.ψ x) (u x) + c • brk (Φ.ψ x) (v x)) =
      (fun x => c • brk (Φ.ψ x) (u x)) + (fun x => c • brk (Φ.ψ x) (v x)) from rfl, map_add]
  map_smul' c' u := by
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, brk_smul_right, RingHom.id_apply]
    rw [show (fun x => c • c' • brk (Φ.ψ x) (u x)) = c' • (fun x => c • brk (Φ.ψ x) (u x)) by
      funext x; simp only [Pi.smul_apply, smul_comm c c'], map_smul]

lemma sumNp {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (Φ : Quad S N) (c : ℂ) (l : F0)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ c)) l = NpfullL hG Φ c l := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [NpL_apply]
  exact sum_lin0 hD (NpfullL hG Φ c) l hl

/-- **`vwgOp` is `vwiiOp` with `c₃ = c₄ = 1`** where the terms (e) are followed by `π` and `𝒩'` agrees with `𝒩` on
`λ = ΛA`. -/
lemma vwgOp_eq_vwiiOp (Λ : F1 →L[ℂ] F0) (Mo No No' : F0 →L[ℂ] E3) (L0L : F0 →L[ℂ] F0) (LmuL : Fin 4 → F0 →L[ℂ] F0)
    (L0A : F1 →L[ℂ] F0) (LmuA : Fin 4 → F1 →L[ℂ] F0) (T2 : F0 →L[ℂ] E3) (T3 : Fin 4 → F0 →L[ℂ] E3)
    (T4 : E3 →L[ℂ] E3) (Po : F0 →L[ℂ] F0) (Co : F0 →L[ℂ] E3) (Sd : E3 →L[ℂ] F0) (A : F1)
    (hN : No (Λ A) = No' (Λ A)) :
    vwgOp Λ Mo No ((piL hG S).comp L0L) (fun μ => (piL hG S).comp (LmuL μ)) ((piL hG S).comp L0A)
        (fun μ => (piL hG S).comp (LmuA μ)) T2 T3 T4 Po Co Sd A =
      vwiiOp hG 1 1 Λ Mo No' L0L LmuL L0A LmuA T2 T3 T4 Po Co Sd A := by
  simp only [vwgOp, vwiiOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply, one_smul, hN]

end WalkFamilies
end CoreLean

end
