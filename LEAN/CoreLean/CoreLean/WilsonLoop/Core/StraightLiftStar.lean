module

public import CoreLean.QLie
public import CoreLean.WilsonLoop.Core.StraightLiftComplement
public import CoreLean.WilsonLoop.Core.WeightedPairingStar
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.RemainderReal
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.RingInverseComm
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.MapStar

/-!
# The corrected straight lift and the conjugate transpose

At a unitary gauge field with small plaquettes the lift `𝓛` of Supplement `lem:form-lift` commutes
with the conjugate transpose of the values, and so does its transpose `𝓛ᵀ` for the trace pairing.
Since `𝔤` is the Hermitian part of `𝔤ᶜ`, the transposed lift preserves the forms with values in
`𝔤`.

## Main statements

* `RelativeAverage.Qlin_star`: the linear part of the relative average commutes with the conjugate
  transpose, if the logarithms of the averages are Hermitian along the real rays of Hermitian forms.
* `MultiscaleAverages.straightStepT_star`, `faceInv_star`, `straightLift_star`: the same for the
  straight transpose, the inverse face blocks and the lift.
* `MultiscaleAverages.stepTranspose_star_apply`: a transpose commutes with the conjugate transpose
  at a bond, if the map does on the forms carried by this bond.
* `MultiscaleAverages.exists_straightLiftT_star`: the transposed lift.
* `MultiscaleAverages.exists_straightLiftT_mem_lie`: the transposed lift preserves `𝔤`.

## Implementation notes

The Hermitian matrices are the Lie algebra of the full unitary group. So the reality of the
averages is `QLie.Qlin_mem_lie` for `RetainedUnit.unitaryGauge`, and the threshold for the
plaquettes depends on `N` and `h` only. It is needed only near the argument of the lift.

## References

Supplement `lem:form-lift`(i), (ii), (iv), `lem:two-lattice-products`.
Core `eq:linear-part`, `prop:relative-average`, `lem:lie-algebra`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa ConcretePairing Blocks BlockHolonomies RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RelativeAverage

open RegularAverages

variable {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}

/-- **The linear part of the relative average commutes with the conjugate transpose** (Core
`eq:linear-part`, `prop:relative-average`), if the logarithms of the averages are Hermitian along
the real rays of Hermitian forms. -/
theorem Qlin_star (hV : QLie.RayLie unitaryGauge V y μ h) (B : Form1 N n) :
    Qlin V y μ h (star B) = star (Qlin V y μ h B) := by
  have hGc := unitaryGauge_isClosed (N := N)
  refine LinearMap.map_star_of_isSelfAdjoint (Qlin V y μ h).toLinearMap (fun A hA ↦ ?_) B
  exact WilsonLoop.mem_lie_unitaryGauge_iff.1
    (QLie.Qlin_mem_lie (GaugeGroup.lieInput_of_isClosed hGc) hGc hV fun ν z ↦
      WilsonLoop.mem_lie_unitaryGauge_iff.2 (congrFun₂ hA.star_eq ν z))

/-- **The logarithm of the relative average stays in `𝔤` along real rays at a bond with small
plaquettes on its box** (Core `prop:relative-average`): the local form of
`QLie.exists_pos_forall_rayLie`, with a threshold which depends on `G` and `h` only. -/
theorem _root_.CoreLean.QLie.exists_rayLie_of_plaqBoundHS (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] {V : Config N n}, LatticeKappa.IsGField G V →
      4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4),
        PlaqBoundHS V (boxR y (loD h) (hiD h μ μ)) c → QLie.RayLie G V y μ h := by
  choose c hc hray using QLie.rayLie_of_regular (N := N) G hGc h
  refine ⟨univ.inf' univ_nonempty c, (lt_inf'_iff _).2 fun μ _ ↦ hc μ, ?_⟩
  intro n _ V hV hn y μ hP
  refine hray μ V hV hn y _ 0 (hc μ).le le_rfl le_rfl (hc μ).le
    (fun ρ σ z hz ↦ (hP ρ σ z hz).trans (inf'_le c (mem_univ μ))) 0
    (fun _ _ ↦ GaugeGroup.zero_mem_lie _) (fun _ _ _ ↦ by simp) V fun _ _ _ _ ↦ ?_
  rw [AverageHolo.moveC_zero]

/-- `Qlin_star` at a unitary gauge field with small plaquettes on the box of the bond (Core
`prop:relative-average`), with a threshold which depends on `N` and `h` only. -/
theorem exists_Qlin_star (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] {V : Config N n}, V.IsGaugeField → 4 * h + 4 ≤ n →
      ∀ (y : Site n) (μ : Fin 4), PlaqBoundHS V (boxR y (loD h) (hiD h μ μ)) c →
        ∀ B, Qlin V y μ h (star B) = star (Qlin V y μ h B) := by
  obtain ⟨c, hc, H⟩ := QLie.exists_rayLie_of_plaqBoundHS (N := N) unitaryGauge
    unitaryGauge_isClosed h
  exact ⟨c, hc, fun hV hn y μ hP ↦ Qlin_star (H hV hn y μ hP)⟩

end RelativeAverage

namespace MultiscaleAverages

open RelativeAverage RegularAverages

variable {h m k j : ℕ} {V : Config N (nn h m k j)}

local notation "Coarse" => nn h m k (j + 1)
local notation "Fine" => nn h m k j

/-- The conjugate transpose of a form carried by one bond. -/
theorem single1_star {n : ℕ} [NeZero n] (μ : Fin 4) (y : Site n) (X : Mat) :
    single1 μ y (star X) = star (single1 μ y X) := by
  funext ν z
  simp only [Pi.star_apply, single1_apply]
  split_ifs <;> simp

/-! ### The parts of the lift -/

/-- The straight transpose commutes with the conjugate transpose at a unitary gauge field
(Supplement `lem:form-lift`(ii), `lem:average-square`). -/
theorem straightStepT_star (hj : j < k) (hV : V.IsGaugeField) (Z : Form1 N Coarse) :
    straightStepT V (star Z) = star (straightStepT V Z) := by
  have hline (μ : Fin 4) (z : Site Fine) (t : ℕ) (X : Mat) :
      lineBack V μ hj z t (star X) = star (lineBack V μ hj z t X) := by
    obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj z
    rw [hx, lineBack_ofs, lineBack_ofs]
    simp only [star_smul, star_sum, star_inv₀, star_natCast, Matrix.star_eq_conjTranspose,
      SmallFieldDecay.Ad_conjTranspose (hol_isU hV _).inv]
  funext μ s
  simp only [Pi.star_apply, straightStepT_apply V μ hj, hline, star_smul, star_sum, star_inv₀,
    star_natCast]

/-- The restriction to the crossing bonds commutes with the conjugate transpose. -/
theorem crossMask_star (hj : j < k) (B : Form1 N Fine) :
    crossMask hj (star B) = star (crossMask hj B) := by
  funext ν z
  simp only [Pi.star_apply, crossMask_apply]
  by_cases hz : CrossesBlock hj ν z
  · simp only [Form1.cutOff_apply_of_mem hz, Pi.star_apply]
  · simp only [Form1.cutOff_apply_of_notMem hz, star_zero]

/-- The diagonal block commutes with the conjugate transpose where the average does (Supplement
`lem:form-lift`(i)). -/
theorem faceN_star (hj : j < k) (hV : V.IsGaugeField) {μ : Fin 4} {y : Site Coarse}
    (hQ : ∀ B, Qlin V (up h m k j y) μ h (star B) = star (Qlin V (up h m k j y) μ h B))
    (X : Mat) : faceN V μ y hj (star X) = star (faceN V μ y hj X) := by
  rw [faceN_apply, faceN_apply, ← hQ, ← crossMask_star, ← straightStepT_star hj hV]
  rfl

/-- The inverse block commutes with the conjugate transpose where the average does (Supplement
`lem:form-lift`(i)). No bound of the block is needed. -/
theorem faceInv_star (hj : j < k) (hV : V.IsGaugeField) {μ : Fin 4} {y : Site Coarse}
    (hQ : ∀ B, Qlin V (up h m k j y) μ h (star B) = star (Qlin V (up h m k j y) μ h B))
    (X : Mat) : faceInv V μ y hj (star X) = star (faceInv V μ y hj X) := by
  rw [faceInv, _root_.smul_apply, _root_.smul_apply, star_smul, star_natCast,
    ContinuousLinearMap.ringInverse_apply_comm (star_zero _) fun Y ↦ ?_]
  rw [_root_.smul_apply, _root_.smul_apply, star_smul, star_natCast, faceN_star hj hV hQ]

/-! ### The lift and its transpose -/

/-- **The corrected lift commutes with the conjugate transpose** (Supplement
`lem:form-lift`(ii), (iv)) at a unitary gauge field, if the averages do at the bonds at which the
defect `(Q₁ 𝒯 - 1)X` or the defect of `X*` does not vanish. -/
theorem straightLift_star (hj : j < k) (hV : V.IsGaugeField) (D : Site Coarse → Prop)
    {X : Form1 N Coarse}
    (hQ : ∀ ν z, (Qstep h m k j V (straightStepT V X) - X) ν z ≠ 0 ∨
        (Qstep h m k j V (straightStepT V (star X)) - star X) ν z ≠ 0 →
      ∀ B, Qlin V (up h m k j z) ν h (star B) = star (Qlin V (up h m k j z) ν h B)) :
    straightLift V hj D (star X) = star (straightLift V hj D X) := by
  have hdefect (ν z) : faceInv V ν z hj
        (Form1.restrictOn D (Qstep h m k j V (straightStepT V (star X)) - star X) ν z) =
      star (faceInv V ν z hj
        (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) ν z)) := by
    by_cases hz : (ν, z) ∈ Form1.bondsIn D
    · rw [Form1.restrictOn_apply_of_mem _ hz, Form1.restrictOn_apply_of_mem _ hz]
      by_cases h₀ : (Qstep h m k j V (straightStepT V X) - X) ν z ≠ 0 ∨
          (Qstep h m k j V (straightStepT V (star X)) - star X) ν z ≠ 0
      · rw [← faceInv_star hj hV (hQ ν z h₀)]
        simp only [Pi.sub_apply, Pi.star_apply, Qstep_apply, straightStepT_star hj hV,
          hQ ν z h₀, star_sub]
      · rw [not_or, not_not, not_not] at h₀
        rw [h₀.1, h₀.2, map_zero, star_zero]
    · rw [Form1.restrictOn_apply_of_notMem _ hz, Form1.restrictOn_apply_of_notMem _ hz, map_zero,
        star_zero]
  funext ν s
  rw [Pi.star_apply, Pi.star_apply, straightLift_apply, straightLift_apply, star_sub,
    ← crossMask_apply, ← crossMask_apply, funext₂ hdefect, straightStepT_star hj hV]
  refine congrArg (_ - ·) ?_
  exact congrFun₂ ((congrArg _ (straightStepT_star hj hV _)).trans (crossMask_star hj _)) ν s

/-- **The lift of a form carried by one bond commutes with the conjugate transpose** (Supplement
`lem:form-lift`(iv)), for a unitary gauge field with small plaquettes in the box of radius `5L`
about the bond. The threshold depends on `N` and `h` only. -/
theorem exists_straightLift_single_star (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ (y : Site (nn h m k (j + 1))),
        PlaqBoundHS V (WilsonLoop.siteBox (up h m k j y) (5 * (2 * h + 1))) c →
        ∀ (μ : Fin 4) (X : Matrix (Fin N) (Fin N) ℂ),
          straightLift V hj ⊤ (single1 μ y (star X)) =
            star (straightLift V hj ⊤ (single1 μ y X)) := by
  obtain ⟨c, hc, H⟩ := exists_Qlin_star N h
  refine ⟨c, hc, fun {m k j} hj hn {V} hV y hP μ X ↦ ?_⟩
  have hcarried (Y : Matrix (Fin N) (Fin N) ℂ) (ν z) (hz : single1 μ y Y ν z ≠ 0) :
      dinf (up h m k j z) (up h m k j y) ≤ 0 := by
    obtain rfl : z = y := by
      by_contra hne
      exact hz ((single1_apply ..).trans (ite_eq_right fun e ↦ hne e.2))
    exact (dinf_self _).le
  rw [single1_star]
  refine straightLift_star hj hV ⊤ fun ν z hz ↦ H hV hn _ ν (hP.mono (fun x hx ↦ ?_) le_rfl)
  have hzy : dinf (up h m k j z) (up h m k j y) ≤ 0 + 2 * (3 * h + 1) := by
    rcases hz with hz | hz
    · exact dinf_le_of_defect_ne_zero hj (hcarried X) hz
    · rw [← single1_star] at hz
      exact dinf_le_of_defect_ne_zero hj (hcarried (star X)) hz
  have hx' : dinf x (up h m k j z) ≤ 3 * h + 1 := dinf_le_of_mem_boxR_of_bounds hx fun σ ↦ by
    simp only [loD, hiD]
    split_ifs <;> omega
  have := dinf_triangle x (up h m k j z) (up h m k j y)
  exact WilsonLoop.mem_siteBox.2 (by omega)

/-- **Transposes and the conjugate transpose, at one bond** (Supplement `lem:average-square`, the
single-bond test): the local form of `ConcretePairing.transpose_star`. -/
theorem stepTranspose_star_apply {n n' : ℕ} [NeZero n] [NeZero n'] {r : ℂ} (hr : star r = r)
    {T : Form1 N n →ₗ[ℂ] Form1 N n'} {μ : Fin 4} {s : Site n}
    (hT : ∀ X, T (single1 μ s (star X)) = star (T (single1 μ s X))) (Z : Form1 N n') :
    stepTranspose r T (star Z) μ s = star (stepTranspose r T Z μ s) := by
  have hstar (X Y : Mat) : ntr (X * star Y) = star (ntr (star X * Y)) := by
    rw [ntr_mul_comm X, ← star_star (star Y * X), star_mul, star_star]
    exact ntr_conjTranspose _
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, sub_eq_zero]
  generalize star (_ : Mat) = A
  rw [hstar, ntr_mul_stepTranspose, ntr_mul_stepTranspose, hT]
  simp only [star_mul', star_pow, hr, star_sum, Pi.star_apply, hstar]

/-- **The transposed lift commutes with the conjugate transpose** (Supplement `lem:form-lift`(iv)),
for a unitary gauge field with small plaquettes in the box of radius `5L` about the first end of
the coarse bond. The threshold depends on `N` and `h` only. -/
theorem exists_straightLiftT_star (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ (y : Site (nn h m k (j + 1))),
        PlaqBoundHS V (WilsonLoop.siteBox (up h m k j y) (5 * (2 * h + 1))) c →
        ∀ (g : Form1 N (nn h m k j)) (μ : Fin 4),
          straightLiftT V hj ⊤ (star g) μ y = star (straightLiftT V hj ⊤ g μ y) := by
  obtain ⟨c, hc, H⟩ := exists_straightLift_single_star N h
  exact ⟨c, hc, fun hj hn _ hV y hP g μ ↦
    stepTranspose_star_apply (by simp) (H hj hn hV y hP μ) g⟩

/-- **The transposed lift preserves `𝔤`** (Supplement `lem:form-lift`(iv),
`lem:two-lattice-products`), for a gauge field with values in `G` and small plaquettes in the box
of radius `5L` about the first end of the coarse bond. By `straightLiftT_mem_lieC` it preserves
`𝔤ᶜ`, and by `exists_straightLiftT_star` the Hermitian matrices. The hypothesis on `g` is on the
bonds which the lift reads. -/
theorem exists_straightLiftT_mem_lie (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput →
      ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, IsGField G V → ∀ (y : Site (nn h m k (j + 1))),
        PlaqBoundHS V (WilsonLoop.siteBox (up h m k j y) (5 * (2 * h + 1))) c →
        ∀ {g : Form1 N (nn h m k j)},
          (∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → g κ b ∈ G.lie) →
          ∀ μ, straightLiftT V hj ⊤ g μ y ∈ G.lie := by
  obtain ⟨c, hc, H⟩ := exists_straightLiftT_star N h
  obtain ⟨d, hd, hd'⟩ := exists_liftRadius N h
  refine ⟨min c d, lt_min hc hd, fun {G} hG {m k j} hj hn {V} hV y hP {g} hg μ ↦ ?_⟩
  refine GaugeGroup.mem_lie_iff.2 ⟨straightLiftT_mem_lieC hG hj hV hd.le hd' ?_
    (fun κ b hb ↦ (GaugeGroup.mem_lie_iff.1 (hg κ b hb)).1) μ, ?_⟩
  · have h5 := WilsonLoop.boxR_subset_siteBox (up h m k j y) (5 * (2 * h + 1))
    push_cast at h5 ⊢
    exact hP.mono h5 (min_le_right _ _)
  · refine (H hj hn hV.gauge y (hP.mono subset_rfl (min_le_left _ _)) g μ).symm.trans ?_
    exact straightLiftT_congr_form hj V y
      (fun κ b hb ↦ (GaugeGroup.mem_lie_iff.1 (hg κ b hb)).2) μ

end MultiscaleAverages

end CoreLean
