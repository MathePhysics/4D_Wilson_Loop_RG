module

public import CoreLean.ZoneIso
public import CoreLean.CurrentIso
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The regular configurations of the polarisation under the isometries

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): "the action and the sets `𝔘(ε₀)` of the sequence,
all of whose domains are the torus, being invariant under `r`". The regularity class bounds the plaquettes and the
current on the domains `Ω_i`; for the minimal sequence of `𝕋` these are `𝕋` or empty. The plaquettes of `rU` are
conjugate to the plaquettes of `U` or to their inverses (`reW_plaq_config`), so that, by `|U(∂p) − 1|² =
2(1 − Re tr U(∂p))` for unitary plaquettes (`plaquette_norm`, `re_ntr_reW`), they have the same distance from `id`
(`hs_plaq_config`); the current is transported (`norm_current_config_le`). So the transport of a regular
configuration with values in `G` is regular with the same constant (`zone_regularField_config`).
* `re_ntr_reW`, `hs_plaq_config`, `config_isGField`, `zone_regularField_config`. -/

open Set Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `Re tr ½(W + W^{−1}) = Re tr W` for a unitary `W`. -/
lemma re_ntr_reW {W : Matˣ} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) : (ntr (reW W)).re = (ntr (W : Mat)).re := by
  have hinv : ((W⁻¹ : Matˣ) : Mat) = (W : Mat)ᴴ := by
    rw [inv_coe_unitary hW]
  unfold reW ntr
  rw [hinv, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose]
  simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.add_im,
    Complex.conj_im, Complex.inv_re, Complex.inv_im, Complex.natCast_re, Complex.natCast_im]
  have h2 : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  rw [h2]
  ring

omit [NeZero N] in
/-- The transport of a gauge field is a gauge field, with values in `G` if the field has. -/
theorem config_isGField (P : SignedPerm) {n : ℕ} [NeZero n] (t : Site n) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) : LatticeKappa.IsGField G (P.config t U) := fun μ x => by
  simp only [SignedPerm.config]
  split_ifs
  · exact G.carrier.inv_mem (hU _ _)
  · exact hU _ _

/-- **The plaquettes of the transport have the distances from `id` of the plaquettes of the field.** -/
theorem hs_plaq_config (P : SignedPerm) {n : ℕ} [NeZero n] (t : Site n) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (μ ν : Fin 4) (x : Site n) :
    hs (((plaq (P.config t U) (P.σ μ) (P.σ ν)
      (P.apply x + (t - ((if P.neg μ then unit n (P.σ μ) else 0) + (if P.neg ν then unit n (P.σ ν) else 0)))) : Matˣ) : Mat) - 1) = hs (((plaq U μ ν x : Matˣ) : Mat) - 1) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hu1 := plaq_mem_unitary (config_isGField P t hU).gauge (P.σ μ) (P.σ ν)
    (P.apply x + (t - ((if P.neg μ then unit n (P.σ μ) else 0) + (if P.neg ν then unit n (P.σ ν) else 0))))
  have hu2 := plaq_mem_unitary hU.gauge μ ν x
  have e1 := plaquette_norm hN _ hu1
  have e2 := plaquette_norm hN _ hu2
  have e3 := congrArg Complex.re (P.reW_plaq_config t U μ ν x)
  rw [re_ntr_reW hu1, re_ntr_reW hu2] at e3
  have hsq : hs (((plaq (P.config t U) (P.σ μ) (P.σ ν)
      (P.apply x + (t - ((if P.neg μ then unit n (P.σ μ) else 0) + (if P.neg ν then unit n (P.σ ν) else 0)))) : Matˣ) : Mat) - 1) ^ 2 =
      hs (((plaq U μ ν x : Matˣ) : Mat) - 1) ^ 2 := by linarith
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1 hsq

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The transport of a regular configuration of the minimal sequence of `𝕋` is regular.** -/
theorem zone_regularField_config (hGc : G.carrier ≤ G.complexified) (P : SignedPerm)
    (t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) {U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))}
    {α : ℝ} (hU : RegularField (zoneT S Q univ j hj) hG U α) :
    RegularField (zoneT S Q univ j hj) hG (P.config t U) α := by
  obtain ⟨hUG, hUb⟩ := hU
  refine ⟨config_isGField P t hUG, fun i hi => ?_⟩
  by_cases hij : i ≤ j
  · have hΩ := zone_Ω_le S Q hj i hij
    refine ⟨fun μ' ν' x' hne _ => ?_, fun μ x _ _ => ?_⟩
    · obtain ⟨μ, rfl⟩ := P.σ.surjective μ'
      obtain ⟨ν, rfl⟩ := P.σ.surjective ν'
      obtain ⟨x, rfl⟩ : ∃ x, P.apply x + (t - ((if P.neg μ then unit _ (P.σ μ) else 0) +
          (if P.neg ν then unit _ (P.σ ν) else 0))) = x' :=
        ⟨P.inv (x' - (t - ((if P.neg μ then unit _ (P.σ μ) else 0) + (if P.neg ν then unit _ (P.σ ν) else 0)))),
          by rw [SignedPerm.apply_inv', sub_add_cancel]⟩
      rw [hs_plaq_config P t hUG μ ν x]
      refine (hUb i hi).1 μ ν x (fun e => hne (by rw [e])) ?_
      rw [hΩ]
      exact ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩
    · refine P.norm_current_config_le hG hGc (PairConcrete.aC_ne _) t hUG (fun μ x => ?_) μ x
      exact (hUb i hi).2 μ x (by rw [hΩ]; trivial) (by rw [hΩ]; trivial)
  · have hΩ := zone_Ω_gt S Q hj i (not_le.1 hij)
    refine ⟨fun μ ν x _ hP => ?_, fun μ x hx _ => ?_⟩
    · have h := hP.1; rw [hΩ] at h; exact absurd h (Set.notMem_empty _)
    · rw [hΩ] at hx; exact absurd hx (Set.notMem_empty _)

end RetainedSmallField
end CoreLean

end
