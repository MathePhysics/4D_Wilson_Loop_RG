module

public import CoreLean.UnitLatticeIVSecond

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iv)(a): the covariance of the unit maps

BALABAN_CORE.tex, l. 7929: "`Q̃`, `C̃`, `h`, and `C` are covariant and `𝐆^{(2)}` is invariant up to the adjoint action on
`B`, by Lemma `lem:unit-maps`(iv)". At `V^w`, for a gauge transformation `w` of `T^{(n)}`:
* `unitLog_gauge_eq`: `(1/i)log(𝐕_B(c)𝐕(c)⁻¹)` at `V^w` is `Ad_{w(c₋)}` of that at `V` along `B ↦ Ad_w⁻¹B` (exact,
  `unitLog_cov`);
* hence `Q̃`, `C̃` (`LQt_gauge`, `Qt_gauge`, `Ct_gauge`), the bilinear part `C̃^{(2)}` (`Ct2bil_gauge`, through
  `fderiv2_of_eventuallyEq`), `q_c` and `(Lq_c)⁻¹` (`qc_gauge`, `qinv_gauge`), `h` and `C` read from `V`
  (`hmapV_gauge`, `CmapV_gauge`) are covariant, all exactly, for every invertible `w`;
* `𝐆^{(2)}` is invariant for a unitary `w` where the transports from the block centres are good (`G2bil_gauge`,
  `btil_cov`, `goodAt_gauge`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Exact

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma AdF_AdF_inv (w : Site n → GLN) (B : Form1 N n) : AdF w (AdF (fun z => (w z)⁻¹) B) = B := by
  funext μ z; simp only [AdF, ← Ad_mul, mul_inv_cancel, Ad_one]

/-- **`(1/i)log(𝐕_B𝐕⁻¹)` at `V^w`** is `Ad_{w(c₋)}` of that at `V` along `B ↦ Ad_w⁻¹B` (`unitLog_cov`). -/
lemma unitLog_gauge_eq {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4) :
    (fun B => unitLog (V.gauge w) B y μ h) =
      (adEquiv (w y)) ∘ (fun B => unitLog V B y μ h) ∘ (adFEquiv (fun z => (w z)⁻¹)) := by
  funext B
  have e := unitLog_cov hn (V := V) (V'' := V.gauge w) (w := w) (y := y) (μ := μ) (fun _ _ _ => rfl)
    (AdF (fun z => (w z)⁻¹) B)
  rw [AdF_AdF_inv] at e
  exact e

/-- **`L·Q̃` is covariant**, exactly. -/
lemma LQt_gauge_exact {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4)
    (B : Form1 N n) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt (V.gauge w) y μ h (AdF w B) = Ad (w y) (((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B) := by
  rw [← ContinuousLinearMap.smul_apply, ← ContinuousLinearMap.smul_apply, LQt_gen, LQt_gen, unitLog_gauge_eq hn,
    ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv, map_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, adFEquiv_apply, adEquiv_apply]
  rw [show AdF (fun z => (w z)⁻¹) (AdF w B) = B by
    funext μ z; simp only [AdF, ← Ad_mul, inv_mul_cancel, Ad_one]]

/-- **`Q̃` is covariant**, exactly. -/
lemma Qt_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4)
    (B : Form1 N n) : Qt (V.gauge w) y μ h (AdF w B) = Ad (w y) (Qt V y μ h B) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e := LQt_gauge_exact hn V w y μ B
  rw [Ad_smul] at e
  exact smul_right_injective Mat hL e

/-- **`C̃` is covariant**, exactly. -/
lemma Ct_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4)
    (B : Form1 N n) : Ct (V.gauge w) (AdF w B) y μ h = Ad (w y) (Ct V B y μ h) := by
  rw [Ct, Ct, unitLog_cov hn (V'' := V.gauge w) (fun _ _ _ => rfl) B, LQt_gauge_exact hn V w y μ B, Ad_sub]

/-- **The bilinear part `C̃^{(2)}` is covariant**, exactly (`fderiv2_of_eventuallyEq`). -/
lemma Ct2bil_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4)
    (B B' : Form1 N n) : Ct2bil (V.gauge w) (AdF w B) (AdF w B') y μ h = Ad (w y) (Ct2bil V B B' y μ h) := by
  have hev : (fun B'' => Ct (V.gauge w) (adFEquiv w B'') y μ h) =ᶠ[𝓝 0]
      (fun B'' => adEquiv (w y) (Ct V B'' y μ h)) :=
    Filter.Eventually.of_forall fun B'' => Ct_gauge hn V w y μ B''
  have h2 := fderiv2_of_eventuallyEq (f := fun B'' => Ct (V.gauge w) B'' y μ h) (g := fun B'' => Ct V B'' y μ h)
    (adFEquiv w) (adEquiv (w y)) hev B B'
  simp only [Ct2bil]
  rw [show AdF w B = adFEquiv w B from rfl, show AdF w B' = adFEquiv w B' from rfl, h2, adEquiv_apply, Ad_smul]

/-- **`q_c` is covariant**: `q_c(V^w)(Ad_{w(b₀₋)}Z) = Ad_{w(c₋)}q_c(V)Z`. -/
lemma qc_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4)
    (Z : Mat) : qc (V.gauge w) y μ h (Ad (w (bZero y μ h).2) Z) = Ad (w y) (qc V y μ h Z) := by
  simp only [qc, ContinuousLinearMap.comp_apply]
  rw [← AdF_deltaB, Qt_gauge hn]

/-- `Ring.inverse (A K B) = B⁻¹ Ring.inverse K A⁻¹` for invertible `A`, `B`. -/
lemma ring_inverse_mul_mul {R : Type*} [MonoidWithZero R] (A A' B B' K : R) (hA : A * A' = 1) (hA' : A' * A = 1)
    (hB : B * B' = 1) (hB' : B' * B = 1) : Ring.inverse (A * K * B) = B' * Ring.inverse K * A' := by
  by_cases hK : IsUnit K
  · obtain ⟨k, rfl⟩ := hK
    let a : Rˣ := ⟨A, A', hA, hA'⟩
    let b : Rˣ := ⟨B, B', hB, hB'⟩
    have e : A * (k : R) * B = ((a * k * b : Rˣ) : R) := by simp [a, b]
    rw [e, Ring.inverse_unit, Ring.inverse_unit]
    simp [a, b, mul_assoc]
  · have hK' : ¬IsUnit (A * K * B) := fun h => hK (by
      have hA'u : IsUnit A' := ⟨⟨A', A, hA', hA⟩, rfl⟩
      have hB'u : IsUnit B' := ⟨⟨B', B, hB', hB⟩, rfl⟩
      have h3 : IsUnit (A' * (A * K * B) * B') := IsUnit.mul (IsUnit.mul hA'u h) hB'u
      have e : A' * (A * K * B) * B' = K := by
        simp only [← mul_assoc, hA', one_mul]; rw [mul_assoc, hB, mul_one]
      rwa [e] at h3)
    rw [Ring.inverse_non_unit _ hK', Ring.inverse_non_unit _ hK]
    simp

/-- **`(Lq_c)⁻¹` is covariant**: `(Lq_c(V^w))⁻¹(Ad_{w(c₋)}X) = Ad_{w(b₀₋)}(Lq_c(V))⁻¹X`. -/
lemma qinv_gauge {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4)
    (X : Mat) :
    Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc (V.gauge w) y μ h) (Ad (w y) X) =
      Ad (w (bZero y μ h).2) (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) X) := by
  set g := w (bZero y μ h).2
  have hq : ((2 * h + 1 : ℕ) : ℂ) • qc (V.gauge w) y μ h =
      AdL (w y) * (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) * AdL g⁻¹ := by
    refine ContinuousLinearMap.ext fun Z => ?_
    have e := qc_gauge hn V w y μ (Ad g⁻¹ Z)
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, AdL_apply, e, Ad_smul]
  have h1 : AdL (w y) * AdL (w y)⁻¹ = (1 : Mat →L[ℂ] Mat) := by
    refine ContinuousLinearMap.ext fun Z => ?_; simp [← Ad_mul]
  have h2 : AdL (w y)⁻¹ * AdL (w y) = (1 : Mat →L[ℂ] Mat) := by
    refine ContinuousLinearMap.ext fun Z => ?_; simp [← Ad_mul]
  have h3 : AdL g⁻¹ * AdL g = (1 : Mat →L[ℂ] Mat) := by
    refine ContinuousLinearMap.ext fun Z => ?_; simp [← Ad_mul]
  have h4 : AdL g * AdL g⁻¹ = (1 : Mat →L[ℂ] Mat) := by
    refine ContinuousLinearMap.ext fun Z => ?_; simp [← Ad_mul]
  rw [hq, ring_inverse_mul_mul _ _ _ _ _ h1 h2 h3 h4]
  simp only [ContinuousLinearMap.mul_apply, AdL_apply]
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

end Exact

section Step

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

lemma AdF_sum {n : ℕ} {ι : Type*} (w : Site n → GLN) (s : Finset ι) (f : ι → Form1 N n) :
    AdF w (∑ i ∈ s, f i) = ∑ i ∈ s, AdF w (f i) := by
  funext μ z
  simp only [AdF, Finset.sum_apply, Ad_sum]

lemma AdF_sub {n : ℕ} (w : Site n → GLN) (A B : Form1 N n) : AdF w (A - B) = AdF w A - AdF w B := by
  funext μ z; simp only [AdF, Pi.sub_apply, Ad_sub]

open Classical in
/-- **`h` read from `V` is covariant**: `h_{V^w}(Ad_{w(c₋)}D) = Ad_w h_V(D)`. -/
lemma hmapV_gauge (S : SeqDom) (n : ℕ) (hn : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (w : Site (nn (hS S) S.mT S.k n) → GLN)
    (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) :
    hmapV S n (V.gauge w) (fun c => Ad (w (cm (hS S) S.mT S.k n c)) (D c)) = AdF w (hmapV S n V D) := by
  simp only [hmapV, AdF_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [qinv_gauge hn V w (cm (hS S) S.mT S.k n c) c.1 (D c), AdF_deltaB]

open Classical in
lemma restrictStarV_gauge (S : SeqDom) (n : ℕ) (w : Site (nn (hS S) S.mT S.k n) → GLN)
    (B : Form1 N (nn (hS S) S.mT S.k n)) : restrictStarV S n (AdF w B) = AdF w (restrictStarV S n B) := by
  funext ν z
  simp only [restrictStarV, AdF]
  split_ifs
  · rfl
  · simp [Ad]

/-- **`C` read from `V` is covariant**: `C_{V^w}(Ad_wB) = Ad_w C_V(B)`. -/
lemma CmapV_gauge (S : SeqDom) (n : ℕ) (hn : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (w : Site (nn (hS S) S.mT S.k n) → GLN)
    (B : Form1 N (nn (hS S) S.mT S.k n)) : CmapV S n (V.gauge w) (AdF w B) = AdF w (CmapV S n V B) := by
  simp only [CmapV]
  rw [restrictStarV_gauge]
  have e : (fun c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) => ((2 * hS S + 1 : ℕ) : ℂ) •
      Qt (V.gauge w) (cm (hS S) S.mT S.k n c) c.1 (hS S) (AdF w (restrictStarV S n B))) =
      fun c => Ad (w (cm (hS S) S.mT S.k n c)) (((2 * hS S + 1 : ℕ) : ℂ) •
        Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B)) := by
    funext c
    rw [Qt_gauge hn, Ad_smul]
  rw [e, hmapV_gauge S n hn, AdF_sub]

/-- **The bilinear part read from `V` is covariant**: `h_{V^w}C̃^{(2)}_{V^w}(Ad_wB, Ad_wB') = Ad_w h_VC̃^{(2)}_V(B, B')`. -/
lemma hmapV_Ct2bil_gauge (S : SeqDom) (n : ℕ) (hn : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (w : Site (nn (hS S) S.mT S.k n) → GLN)
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    hmapV S n (V.gauge w) (fun c => Ct2bil (V.gauge w) (AdF w B) (AdF w B') (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      AdF w (hmapV S n V (fun c => Ct2bil V B B' (cm (hS S) S.mT S.k n c) c.1 (hS S))) := by
  have e : (fun c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) =>
      Ct2bil (V.gauge w) (AdF w B) (AdF w B') (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      fun c => Ad (w (cm (hS S) S.mT S.k n c)) (Ct2bil V B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) :=
    funext fun c => Ct2bil_gauge hn V w _ _ B B'
  rw [e, hmapV_gauge S n hn]

open Classical in
/-- **`𝐆^{(2)}` is invariant** under a unitary `w`, where the transports from the centres of the blocks of `Γ_{n+1}`
are good at `V` (`btil_cov`, `goodAt_gauge`, `ntr (Ad_gX Ad_gY) = ntr (XY)`). -/
lemma G2bil_gauge (S : SeqDom) (n : ℕ) (hn : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (w : Site (nn (hS S) S.mT S.k n) → GLN)
    (hw : ∀ z, ((w z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt V (up (hS S) S.mT S.k n y) (hS S))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n (V.gauge w) (AdF w B) (AdF w B') = G2bil S n V B B' := by
  simp only [G2bil]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x _ => ?_
  have hy' : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hy).2
  have hg := hgood y hy'
  have hg'' : GoodAt (V.gauge w) (up (hS S) S.mT S.k n y) (hS S) := (goodAt_gauge hw).2 hg
  rw [btil_cov hn (fun _ _ _ _ => rfl) hg hg'' x B, btil_cov hn (fun _ _ _ _ => rfl) hg hg'' x B',
    SFCov.ntr_Ad_Ad]

end Step

end RetainedUnit
end CoreLean

end
