module

public import CoreLean.UnitLatticeIVLandau
public import CoreLean.CubicCauchy

@[expose] public section

/-! # The current under the isometries of the torus

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): "it is minimal for them, the action and the sets
`𝔘(ε₀)` of the sequence, all of whose domains are the torus, being invariant under `r`". The regularity class bounds
the current, so its invariance needs the transport of the current: `J(rU) = r_*J(U)` (`current_config`), `r_*` the
transport of the `1`-forms (`isoForm`, `(r_*A)(rb) = A(b)` at a positive image and `−Ad_{U(b)}^{−1}A(b)` at the inverse
of a negative one).

Proof: the current is the derivative of the action, `∂_sA(e^{iasA}U)|₀ = ⟨A, J(U)⟩` (`lem:hessian`(i),
`hasDerivAt_action_expMul`); the action is invariant (`action_config`), `r(e^{iasA}U) = e^{ias r_*A}rU`
(`config_expMul`), and the pairing is invariant under the transport (`pairForm1_isoForm`), so
`⟨r_*A, J(rU) − r_*J(U)⟩ = 0` for every `A` with values in `𝔤^c`; every such form is a transport
(`isoForm_preimage_lieC`), and a form with values in `𝔤^c` orthogonal to the forms with values in `𝔤^c` vanishes
(`proj_zero_of_orth`, `proj_of_mem`).
* `current_config`, `norm_isoForm_le`, `norm_current_config_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (P : SignedPerm)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The current of the transport is the transport of the current.** -/
theorem current_config (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (t : Site n) (U : Config N n)
    (hU : ∀ μ x, U μ x ∈ G.complexified) :
    current a hG (P.config t U) = RetainedUnit.isoForm P t U (current a hG U) := by
  have hUr := P.config_mem t U hU
  have horth : ∀ C', (∀ μ x, C' μ x ∈ G.lieC) →
      pair1 a C' (current a hG (P.config t U) - RetainedUnit.isoForm P t U (current a hG U)) = 0 := by
    intro C' hC'
    obtain ⟨C, rfl, hC⟩ := P.isoForm_preimage_lieC hG t U hU C' hC'
    have h1 := hasDerivAt_action_expMul a hG ha hUr (P.isoForm_lieC hG t U hU C hC)
    have h2 := hasDerivAt_action_expMul a hG ha hU hC
    have e : (fun s : ℂ => action (expMul a (s • RetainedUnit.isoForm P t U C) (P.config t U))) =
        fun s : ℂ => action (expMul a (s • C) U) := by
      funext s; rw [← P.config_expMul, P.action_config]
    rw [e] at h1
    have h3 := h1.unique h2
    have e1 : pair1 a (RetainedUnit.isoForm P t U C) (RetainedUnit.isoForm P t U (current a hG U)) =
        pair1 a C (current a hG U) := by
      rw [← ConcretePairing.pairForm1_apply, ← ConcretePairing.pairForm1_apply, P.pairForm1_isoForm]
    rw [CoreLean.pair1_sub_right, h3, e1, sub_self]
  have hmem : ∀ μ x, (current a hG (P.config t U) - RetainedUnit.isoForm P t U (current a hG U)) μ x ∈ G.lieC :=
    fun μ x => (G.lieCSubmodule hG).sub_mem (current_mem a hG hUr μ x)
      (P.isoForm_lieC hG t U hU _ (current_mem a hG hU) μ x)
  rw [← sub_eq_zero]
  funext μ x
  have hp := SignedPerm.proj_zero_of_orth hG _ fun Z hZ => by
    have h := horth (single1 μ x Z) (SignedPerm.single1_mem hG μ x hZ)
    rw [CoreLean.pair1_single1] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 4 ha)
  rw [proj_of_mem hG (hmem μ x)] at hp
  exact hp

omit [NeZero N] in
/-- **The transport of a form at a gauge field preserves the bounds of its values.** -/
theorem norm_isoForm_le {n : ℕ} [NeZero n] (t : Site n) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier)
    {A : Form1 N n} {c : ℝ} (hA : ∀ μ x, ‖A μ x‖ ≤ c) (ν : Fin 4) (y : Site n) :
    ‖RetainedUnit.isoForm P t U A ν y‖ ≤ c := by
  simp only [RetainedUnit.isoForm, form]
  split_ifs
  · rw [norm_neg, GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hU _ _))]; exact hA _ _
  · exact hA _ _

/-- **The current of the transport of a gauge field is bounded by the bound of its current.** -/
theorem norm_current_config_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) {n : ℕ} [NeZero n] {a : ℂ}
    (ha : a ≠ 0) (t : Site n) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier) {c : ℝ}
    (hJ : ∀ μ x, ‖current a hG U μ x‖ ≤ c) (ν : Fin 4) (y : Site n) :
    ‖current a hG (P.config t U) ν y‖ ≤ c := by
  rw [P.current_config hG ha t U fun μ x => hGc (hU μ x)]
  exact P.norm_isoForm_le t hU hJ ν y

end SignedPerm
end RetainedSmallField
end CoreLean

end
