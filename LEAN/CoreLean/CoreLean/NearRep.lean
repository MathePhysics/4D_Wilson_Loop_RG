module

public import CoreLean.NearForm
public import CoreLean.CubicCauchy

@[expose] public section

/-! # `prop:near-pairs`, NP4: the representative with the real part `id`

Proof of `prop:near-pairs`, "The representative": "the pair `(W, J(W))` is the transform by `w` of the pair
`(e^{ia₀𝓗}, J(e^{ia₀𝓗}))`, … and this pair is the representative with the real part `id` and the complex part `𝓗`.
The condition (i) of Definition `def:pair-space` holds for the real part `id`, with `A = 0` on every box", and (ii) on
`X ⊂ □^{∼2}` by `near_form_bounds`.

* `nearOne_value`, `one_value`: the trivial configurations read on the torus are `id`.
* `nearH_mem`: `𝓗(B) ∈ 𝔤^c` (`RetainedSupportMovedMinimiserAt`); `nearE_apply`: `e^{ia₀𝓗}(b) = e^{ia₀𝓗(b)}`;
  `nearE_mem`: `e^{ia₀𝓗}` has its values in `G^c`, so that its current lies in `𝔤^c` (`current_mem`).
* `boxGauge_one`, `plaq_one_le`: the condition (i) for the real part `id` (`v = id`, `A = 0`).
* `near_form_sup`, `near_form_grad`: the condition (ii) on `X ⊂ □^{∼2}` (`near_form_bounds`, `supOn_le_iff`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational
  StepCubes WalkLocal RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The trivial configuration of `T_j`, read on the torus, is `id`. -/
theorem nearOne_value {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (j : ℕ) (hj : j ≤ S.k) :
    supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = fun _ _ => 1 := by
  funext μ y
  unfold supportedConfigValue nearOne restrictSupport
  split_ifs <;> rfl

omit [NeZero N] in
/-- The trivial configuration on the bonds of `X`, read on the torus, is `id`. -/
theorem one_value (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) :
    supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (fun _ _ => (1 : Matˣ))) =
      fun _ _ => 1 := by
  funext μ y
  unfold supportedConfigValue restrictSupport
  split_ifs <;> rfl

/-- **`𝓗(B) ∈ 𝔤^c`** in the polydisc of the chart. -/
theorem nearH_mem {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBl : ∀ cb, B cb ∈ G.lieC) : ∀ μ x, nearH c B μ x ∈ G.lieC := by
  obtain ⟨-, -, hAll⟩ := c.move
  exact (hAll B hB hBl).2.1

/-- **`e^{ia₀𝓗}(b) = e^{ia₀𝓗(b)}`.** -/
theorem nearE_apply {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : nearE c B μ x = expU ((Complex.I * aC S) • nearH c B μ x) := by
  unfold nearE
  rw [nearOne_value]
  show expU (Complex.I • (aC S • nearH c B μ x)) * 1 = _
  rw [mul_one, smul_smul]

/-- **`e^{ia₀𝓗}` has its values in `G^c`.** -/
theorem nearE_mem {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hH : ∀ μ x, nearH c B μ x ∈ G.lieC) : ∀ μ x, nearE c B μ x ∈ G.complexified := by
  intro μ x
  rw [nearE_apply, ← smul_smul]
  exact Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem _ (hH μ x), rfl⟩

omit [NeZero N] in
/-- **The condition (i) on the boxes for the real part `id`**: `v = id`, `A = 0`. -/
theorem boxGauge_one (S : SeqDom) (j : ℕ) (B : CoverGridBox) {K : ℝ} (hK : 0 ≤ K) :
    BoxGauge (G := G) S (fun _ _ => (1 : Matˣ)) j B K := by
  refine ⟨fun _ => 1, fun _ _ => 0, fun _ _ => G.carrier.one_mem, fun μ x _ _ => ?_, fun μ x _ _ => ?_,
    fun μ ν x _ _ _ _ => ?_⟩
  · simp
  · simpa using hK
  · simpa using hK

omit [NeZero N] in
/-- **The plaquettes of `id`** are `0`. -/
theorem plaq_one_le (S : SeqDom) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    hs ((plaq (fun _ _ => (1 : Matˣ)) μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2 := by
  rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl, LevelsBridge.plaq_oneC, Units.val_one,
    sub_self, CoreLean.SupportCont.hs_zero]
  positivity

/-- **`a_j‖𝓗‖_∞ ⩽ C_mm‖B‖` on `X ⊂ □^{∼2}`.** -/
theorem near_form_sup {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (hjn : j ≤ n + 1) (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBl : ∀ cb, B cb ∈ G.lieC) (X : Set (Tor (ellT S.L S.mT)))
    (hX : X ⊆ cube2 S n k) :
    sp S.L S.k j * sup1On S X (formValue S X (fun b : XBonds S X => nearH c B b.val.1 b.val.2)) ≤
      Q.P.Cmm * ‖B‖ := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hC : 0 ≤ Q.P.Cmm * ‖B‖ := mul_nonneg (Q.P.B₆_nonneg.trans Q.P.B₆_le) (norm_nonneg _)
  rw [mul_comm, ← le_div_iff₀ hsp]
  refine (supOn_le_iff (div_nonneg hC hsp.le)).2 fun q hq => ?_
  rw [le_div_iff₀ hsp]
  have hqX : (q.1, q.2) ∈ supportBondSet S (fineSet S X) := hq
  show ‖formValue S X _ q.1 q.2‖ * _ ≤ _
  rw [formValue_on S _ hqX, mul_comm]
  exact (near_form_bounds S Q hn k hM hj hjn c B hB hBl q.2 (hX hq.1)).1 q.1

/-- **`a_j²‖∇_{id}𝓗‖_∞ ⩽ C_mm‖B‖` on `X ⊂ □^{∼2}`.** -/
theorem near_form_grad {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (hjn : j ≤ n + 1) (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBl : ∀ cb, B cb ∈ G.lieC) (X : Set (Tor (ellT S.L S.mT)))
    (hX : X ⊆ cube2 S n k) :
    sp S.L S.k j ^ 2 * supGradOn S X (fun _ _ => 1)
      (formValue S X (fun b : XBonds S X => nearH c B b.val.1 b.val.2)) ≤ Q.P.Cmm * ‖B‖ := by
  have hsp := pow_pos (Lattices.sp_pos (k := S.k) S.Lpos j) 2
  have hC : 0 ≤ Q.P.Cmm * ‖B‖ := mul_nonneg (Q.P.B₆_nonneg.trans Q.P.B₆_le) (norm_nonneg _)
  rw [mul_comm, ← le_div_iff₀ hsp]
  refine (supOn_le_iff (div_nonneg hC hsp.le)).2 fun q hq => ?_
  rw [le_div_iff₀ hsp, mul_comm]
  obtain ⟨h0, h1, h2, h3⟩ := hq
  -- on the four corners of the plaquette the form is `𝓗`
  have e : ∀ ν y, y ∈ fineSet S X → y + unit _ ν ∈ fineSet S X →
      formValue S X (fun b : XBonds S X => nearH c B b.val.1 b.val.2) ν y = nearH c B ν y :=
    fun ν y hy hy' => formValue_on S _ (show (ν, y) ∈ supportBondSet S (fineSet S X) from ⟨hy, hy'⟩)
  have hgr : Transports.gradU (aC S) (fun _ _ => 1)
      (formValue S X (fun b : XBonds S X => nearH c B b.val.1 b.val.2)) (q.1, q.2.1) q.2.2 =
      Transports.gradU (aC S) (fun _ _ => 1) (nearH c B) (q.1, q.2.1) q.2.2 := by
    show Dfw (aC S) _ q.1 _ q.2.2 = Dfw (aC S) _ q.1 _ q.2.2
    unfold Dfw
    rw [e q.2.1 q.2.2 h0 h2, e q.2.1 (q.2.2 + unit _ q.1) h1 h3]
  rw [hgr]
  exact (near_form_bounds S Q hn k hM hj hjn c B hB hBl q.2.2 (hX h0)).2 (q.1, q.2.1)

end RetainedSmallField
end CoreLean

end
