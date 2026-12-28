module

public import CoreLean.VW3e6
public import CoreLean.VW3e7
public import CoreLean.VW4c
public import CoreLean.VW4d2

@[expose] public section

/-! # `lem:vertex-walks`(ii): the sums of the terms of one cube

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10215): "the terms of one cube sum to the operators of which they
are the parts". Each term of one cube is a linear map evaluated at `h_□²f`; the maps without the cutoff are
`MfullL` (term (c)), `NfullL` (term (d)), `kVL`, `k0VL` (the forms `½k_μ`, `½k₀` of `eq:vertex-weak` in `(A₂, λ₂)`),
`CfullL` (term (a)); with `Σ_{□ ∈ 𝒟}h_□² = 1` on the torus (`sum_lin0`, `sum_lin1`) the sums over the cubes of `𝒟` are
these maps, and term (b) on sources in divergence form sums to the `0`-form. A family indexed by the cubes of `𝒟` is an
expansion of the sum of its terms (`oneCube_expansion`, the index set being finite).
* `kVL`, `k0VL`, `MfullL`, `NfullL`, `oneCube_expansion`, `sumM`, `sumN`, `sumLmuL`, `sumL0L`, `sumLmuA`, `sumL0A`,
  `sumC`, `sumSdiv`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- `(A₂, λ₂) ↦ ½k_μ`. -/
def kVL (Φ : Quad S N) (μ : Fin 4) : (F1 × F0) →ₗ[ℂ] F0 where
  toFun v := (1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U v.1 v.2 Φ.K Φ.ψ Φ.p μ
  map_add' v w := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      kV_add (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p, smul_add]
  map_smul' c v := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, kV_smul (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p,
      RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

/-- `(A₂, λ₂) ↦ ½k₀`. -/
def k0VL (Φ : Quad S N) : (F1 × F0) →ₗ[ℂ] F0 where
  toFun v := (1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U v.1 v.2 Φ.K Φ.ψ Φ.p
  map_add' v w := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      k0V_add (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p, smul_add]
  map_smul' c v := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, k0V_smul (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p,
      RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

/-- `λ ↦ (i[K, λ], i[ψ, λ], ½m̃(λ))`. -/
def MfullL (Φ : Quad S N) : F0 →ₗ[ℂ] E3 where
  toFun u := (fun μ ν x => I • brk (Φ.K μ ν x) (u x), fun x => I • brk (Φ.ψ x) (u x),
    (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J u)
  map_add' u v := by
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_) (Prod.ext (funext fun x => ?_) ?_)
    · simp only [Prod.fst_add, Pi.add_apply, brk_add_right, smul_add]
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, brk_add_right, smul_add]
    · simp only [Prod.snd_add, mTilde_add, smul_add]
  map_smul' c u := by
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_) (Prod.ext (funext fun x => ?_) ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, brk_smul_right, RingHom.id_apply, smul_comm I c]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, brk_smul_right, RingHom.id_apply, smul_comm I c]
    · simp only [Prod.smul_snd, mTilde_smul, RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

/-- `λ ↦ (0, c[ψ, λ], 0)`. -/
def NfullL (Φ : Quad S N) (c : ℂ) : F0 →ₗ[ℂ] E3 where
  toFun u := (0, fun x => c • brk (Φ.ψ x) (u x), 0)
  map_add' u v := by
    refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_) (by simp))
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, brk_add_right, smul_add]
  map_smul' c' u := by
    refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_) (by simp))
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, brk_smul_right, RingHom.id_apply, smul_comm c c']

omit [NeZero N] in
/-- **A family indexed by a finite set is an expansion of the sum of its terms.** -/
lemma oneCube_expansion {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} [Fintype I] (K : I → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) :
    IsWalkExpansion K Φ (∑ ι, K ι Φ) := fun f => by
  rw [ContinuousLinearMap.sum_apply]
  exact hasSum_fintype _

lemma sumM (Φ : Quad S N) (l : F0)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (MopL hD q.1 Φ)) l = MfullL Φ l := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin0 hD (MfullL Φ) l hl

lemma sumN (Φ : Quad S N) (c : ℂ) (l : F0)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (NopL hD q.1 Φ c)) l = NfullL Φ c l := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin0 hD (NfullL Φ c) l hl

lemma sumLmuL (Φ : Quad S N) (μ : Fin 4) (l : F0)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)) l = kVL Φ μ (0, l) := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin0 hD ((kVL Φ μ).comp (LinearMap.inr ℂ F1 F0)) l hl

lemma sumL0L (Φ : Quad S N) (l : F0)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)) l = k0VL Φ (0, l) := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin0 hD ((k0VL Φ).comp (LinearMap.inr ℂ F1 F0)) l hl

lemma sumLmuA (Φ : Quad S N) (μ : Fin 4) (A : F1)
    (hA : ∀ ν x, S.ef x ∉ ΩD → A ν x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)) A = kVL Φ μ (A, 0) := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin1 hD ((kVL Φ μ).comp (LinearMap.inl ℂ F1 F0)) A hA

lemma sumL0A (Φ : Quad S N) (A : F1)
    (hA : ∀ ν x, S.ef x ∉ ΩD → A ν x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)) A = k0VL Φ (A, 0) := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin1 hD ((k0VL Φ).comp (LinearMap.inl ℂ F1 F0)) A hA

lemma sumC (l : F0)
    (hl : ∀ x, S.ef x ∉ ΩD → l x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (CopL hD q.1)) l =
      ((0 : Form2 N (SequenceAverages.N0 S)), l, (0 : Form1 N (SequenceAverages.N0 S))) := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact sum_lin0 hD (LinearMap.inr ℂ (Form2 N (SequenceAverages.N0 S)) (F0 × F1) ∘ₗ LinearMap.inl ℂ F0 F1) l hl

lemma sumSdiv (s : E3) (hs : ∀ x, S.ef x ∉ ΩD → s.2.1 x = 0) :
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (SdivL hD q.1)) s = s.2.1 := by
  rw [ContinuousLinearMap.sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  have h := partition_site hD s.2.1 hs
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rfl

end WalkFamilies
end CoreLean

end
