module

public import CoreLean.WilsonLoop.Core.AverageSquare
public import CoreLean.WilsonLoop.Core.TwoRunAverages
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm
public import CoreLean.WilsonLoop.Lattice.PathIncrement
import CoreLean.SequenceSymmetry
import CoreLean.SFGaugeTransfer
import CoreLean.UnitLatticeIIIProof
import CoreLean.WilsonLoop.Core.L1Dist
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# The differences in the scalar defect

## Main definitions

* `boundaryDegree` counts crossing bonds at their endpoint in the domain.
* `scalarBoundarySource` and `scalarDefect1` are the two fine sources of the difference pairing.

## Main statements

* `pairForm1_D0_indicator_firstQp_sub` splits the pairing for arbitrary fine forms.
* `scalarDefect1_gauge` proves covariance using regularity only on interior bonds.
* The pointwise estimates distinguish bonds read only by interior bonds from general bonds.

## Implementation notes

The equality uses run A's lattice for the cut-off. For the estimates we use the indices of
run B throughout and allow any step. We work in the gauge of the cube as in `lem:average-square`.
By `D0_gauge` and `scalarDefect1_gauge`, the one-form source for a transformed gradient is
conjugated at its base point, preserving its norm there for a unitary transformation. The
boundary and Hölder estimates require unitary transports only on the block and paths used.
The supremum of the gradient covers
all directions, since the perturbation of the straight average reads transverse bonds too.

## References

Supplement, `prop:scalar-defect` (The differences), `lem:two-run-averages` (ii), (iii),
`lem:average-square`. Core, `prop:relative-average` (ii), (iv).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths BlockHolonomies ConcretePairing Blocks
  MultiscaleAverages SequenceOperators WilsonLoop

variable {N n h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Boundary

variable (a : ℂ) (V : Config N n) (D : Set (Site n))

open Classical in
/-- The four cases of the cut-off difference in Supplement `prop:scalar-defect`. -/
theorem D0_mul_indicator_apply (f : Form0 N n) (μ : Fin 4) (z : Site n) :
    D0 a V (D.indicator f) μ z =
      if z ∈ D then
        if z + unit n μ ∈ D then D0 a V f μ z else -(a⁻¹ • f z)
      else if z + unit n μ ∈ D then a⁻¹ • Ad (V μ z) (f (z + unit n μ)) else 0 := by
  by_cases hz : z ∈ D <;> by_cases hw : z + unit n μ ∈ D <;>
    simp [hz, hw, D0, Dfw, Ad]

open Classical in
/-- The contribution to `ν(z)` of the neighbour `w` in Supplement `prop:scalar-defect`. -/
def crossingWeight {r : ℕ} (S : Set (Site r)) (z w : Site r) : ℕ :=
  if z ∈ S ∧ w ∉ S then 1 else 0

/-- The number of incident boundary bonds counted at the inside endpoint, zero outside
(Supplement `prop:scalar-defect`). Both signs count, including on the two-site circle. -/
def boundaryDegree (z : Site n) : ℕ :=
  ∑ μ : Fin 4, (crossingWeight D z (z + unit n μ) + crossingWeight D z (z - unit n μ))

/-- There are at most eight crossing bonds per site (Supplement `prop:scalar-defect`). -/
theorem boundaryDegree_le (z : Site n) : boundaryDegree D z ≤ 8 := by
  have h (w : Site n) : crossingWeight D z w ≤ 1 := by
    unfold crossingWeight
    split <;> simp
  exact (sum_le_sum (s := univ) (fun μ _ ↦ add_le_add (h (z + unit n μ))
    (h (z - unit n μ)))).trans (by simp)

/-- No crossing at an inside endpoint means zero weight (Supplement `prop:scalar-defect`). -/
theorem boundaryDegree_eq_zero {z : Site n}
    (hz : z ∈ D → ∀ μ, z + unit n μ ∈ D ∧ z - unit n μ ∈ D) :
    boundaryDegree D z = 0 := by
  refine sum_eq_zero fun μ _ ↦ ?_
  by_cases h : z ∈ D
  · simp [crossingWeight, (hz h μ).1, (hz h μ).2]
  · simp [crossingWeight, h]

/-- The boundary mass `a⁻² ν` acting on a coarse scalar (Supplement `prop:scalar-defect`). -/
def boundaryMass (g : Form0 N n) : Form0 N n :=
  fun z ↦ ((a⁻¹) ^ 2 * (boundaryDegree D z : ℂ)) • g z

/-- Discrete Dirichlet energy of two cut-off forms (Supplement `prop:scalar-defect`).
Only the values of the two gradients on interior bonds are needed. -/
theorem pairForm1_D0_indicator [NeZero n] (f g : Form0 N n) (Y Z : Form1 N n)
    (hf : ∀ μ z, (μ, z) ∈ Form1.bondsIn (· ∈ D) → D0 a V f μ z = Y μ z)
    (hg : ∀ μ z, (μ, z) ∈ Form1.bondsIn (· ∈ D) → D0 a V g μ z = Z μ z) :
    pairForm1 a (D0 a V (D.indicator f)) (D0 a V (D.indicator g)) =
      pairForm1 a Y (Form1.restrictOn (· ∈ D) Z) + pairForm0 a f (boundaryMass a D g) := by
  classical
  let B (z w : Site n) :=
    a ^ 4 * ((a⁻¹) ^ 2 * crossingWeight D z w * ntr (f z * g z))
  have hb : pairForm0 a f (boundaryMass a D g) =
      ∑ μ : Fin 4, ∑ z, (B z (z + unit n μ) + B z (z - unit n μ)) := by
    rw [pairForm0, wpair_apply, sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [boundaryMass, Matrix.mul_smul, ntr_smul, boundaryDegree, Nat.cast_sum,
      Nat.cast_add, mul_sum, sum_mul, B, mul_add, add_mul]
  rw [hb, pairForm1_apply, pairForm1_apply, pair1, pair1, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  have shift : (∑ z, B z (z - unit n μ)) = ∑ z, B (z + unit n μ) z := by
    rw [← Equiv.sum_comp (Equiv.addRight (unit n μ)) (fun z ↦ B z (z - unit n μ))]
    simp
  rw [sum_add_distrib, shift, pair0, pair0, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [D0_mul_indicator_apply, D0_mul_indicator_apply, Form1.restrictOn_apply]
  have hzero : ntr (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [ntr]
  by_cases hz : z ∈ D <;> by_cases hw : z + unit n μ ∈ D
  · simp [hz, hw, hf μ z ⟨hz, hw⟩, hg μ z ⟨hz, hw⟩, Form1.mem_bondsIn, B, crossingWeight]
  · simp [hz, hw, Form1.mem_bondsIn, B, crossingWeight, hzero, ntr_smul, pow_two, mul_assoc]
  · simp [hz, hw, Form1.mem_bondsIn, B, crossingWeight, hzero, ntr_smul,
      ntr_Ad_mul, Ad_inv_Ad, pow_two, mul_assoc]
  · simp [hz, hw, Form1.mem_bondsIn, B, crossingWeight, ntr]

/-- Transporting the coarse lattice in the interior pairing of Supplement
`prop:scalar-defect` pulls the domain back along the site identification. -/
theorem pairForm1_restrictOn_cast {r : ℕ} [NeZero r] [NeZero n] (e : r = n)
    (Y Z : Form1 N r) :
    pairForm1 a (Form1.castₗ e Y) (Form1.restrictOn (· ∈ D) (Form1.castₗ e Z)) =
      pairForm1 a Y (Form1.restrictOn (fun z ↦ z.cast e ∈ D) Z) := by
  subst e
  rfl

end Boundary

namespace MultiscaleAverages

/-- The one-form source in Supplement `prop:scalar-defect` with any input `Y`, in particular
`Y = D𝒜`. The domain is on the coarse lattice of this step. -/
def scalarDefect1 (V : Config N (nn h m k j)) (D : Set (Site (nn h m k (j + 1))))
    (Y : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  QstepT h m k j V (Form1.restrictOn (· ∈ D) (Qstep h m k j V Y)) - Y

end MultiscaleAverages

namespace SequenceOperators

variable (a : ℂ) (U : Config N (nn h m (k + 1) 0)) (D : Set (Site (nn h m k 0)))

/-- The boundary source `s₀ᵇ` of Supplement `prop:scalar-defect`, with coarse spacing `a₀`. -/
def scalarBoundarySource (a₀ : ℂ) (A : Form0 N (nn h m (k + 1) 0)) :
    Form0 N (nn h m (k + 1) 0) :=
  firstLift U (boundaryMass a₀ D (firstQp U A))

/-- Supplement `prop:scalar-defect`, the differences, assuming the intertwining relation of
`lem:two-run-averages` (ii) only at interior bonds. There are no support conditions. -/
theorem pairForm1_D0_indicator_firstQp_sub (W : Config N (nn h m k 0))
    (hQ : ∀ f μ z, (μ, z) ∈ Form1.bondsIn (· ∈ D) →
      firstQ U (D0L a U f) μ z = D0L (a * (2 * h + 1 : ℕ)) W (firstQp U f) μ z)
    (F A : Form0 N (nn h m (k + 1) 0)) :
    pairForm1 (a * (2 * h + 1 : ℕ))
        (D0L (a * (2 * h + 1 : ℕ)) W (D.indicator (firstQp U F)))
        (D0L (a * (2 * h + 1 : ℕ)) W (D.indicator (firstQp U A))) -
      pairForm1 a (D0L a U F) (D0L a U A) =
    pairForm1 a (D0L a U F) (scalarDefect1 U (Site.cast (nn_succ_succ h m k 0) ⁻¹' D)
      (D0L a U A)) + pairForm0 a F (scalarBoundarySource U D (a * (2 * h + 1 : ℕ)) A) := by
  have hpair := pairForm1_D0_indicator (a * (2 * h + 1 : ℕ)) W D (firstQp U F) (firstQp U A)
    (firstQ U (D0L a U F)) (firstQ U (D0L a U A))
    (fun μ z hz ↦ (hQ F μ z hz).symm) (fun μ z hz ↦ (hQ A μ z hz).symm)
  rw [firstQ_apply, firstQ_apply, pairForm1_restrictOn_cast] at hpair
  rw [D0L_apply _ W, D0L_apply _ W, hpair, scalarDefect1, map_sub, pairForm1_symm a _
    (QstepT _ _ _ _ _ _), pairForm1_QstepT, pairForm1_symm _ (Form1.restrictOn _ _),
    scalarBoundarySource, SequenceSymmetry.pairForm0_symm a, pairForm0_firstLift,
    SequenceSymmetry.pairForm0_symm _ (boundaryMass _ _ _)]
  exact add_sub_right_comm _ _ _

variable {U}

/-- The intertwining of Supplement `lem:two-run-averages` (ii) for the uncut logarithm
of the cube. Only regularity at the ends and on the loops of interior bonds is used. -/
theorem firstQ_D0L_on_bondsIn
    (hreg : ∀ μ (y : Site (nn h m (k + 1) 1)),
      (μ, y.cast (nn_succ_succ h m k 0)) ∈ Form1.bondsIn (· ∈ D) →
      GoodAt U (up h m (k + 1) 0 y) h ∧
      GoodAt U (up h m (k + 1) 0 (y + unit _ μ)) h ∧
      LoopsGood U (up h m (k + 1) 0 y) μ h) :
    ∀ f μ z, (μ, z) ∈ Form1.bondsIn (· ∈ D) → firstQ U (D0L a U f) μ z =
      D0L (a * (2 * h + 1 : ℕ)) (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U)
        (firstQp U f) μ z := by
  intro f μ z
  obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ h m k 0)).surjective z
  intro hz
  obtain ⟨hg, hg', hl⟩ := hreg μ y hz
  exact firstQ_D0L_apply hg hg' hl loopsIn_true (fun _ _ ↦ rfl) a f

/-- Small plaquettes suffice for the interior intertwining used in
`pairForm1_D0_indicator_firstQp_sub` (Supplement `lem:two-run-averages` (ii)). -/
theorem firstQ_D0L_on_bondsIn_of_plaqBoundHS (hU : U.IsGaugeField)
    {ω r : ℝ} (hω : 0 ≤ ω)
    (hP : ∀ μ (y : Site (nn h m (k + 1) 1)),
      (μ, y.cast (nn_succ_succ h m k 0)) ∈ Form1.bondsIn (· ∈ D) →
      PlaqBoundHS U (RegB (up h m (k + 1) 0 y) h ∪
        RegB (up h m (k + 1) 0 (y + unit _ μ)) h) ω)
    (hc : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1)
    (hr : Real.sqrt N * (4 * (2 * h + 1) ^ 2 * ω) ≤ r)
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    (hlog : ∀ W, Average.InBall r W → log W = LogM (W : Matrix (Fin N) (Fin N) ℂ)) :
    ∀ f μ z, (μ, z) ∈ Form1.bondsIn (· ∈ D) → firstQ U (D0L a U f) μ z =
      D0L (a * (2 * h + 1 : ℕ)) (firstAverage (Average.InBall r) log U) (firstQp U f) μ z := by
  have hbox (μ : Fin 4) (y : Site (nn h m (k + 1) 1))
      (hy : (μ, y.cast (nn_succ_succ h m k 0)) ∈ Form1.bondsIn (· ∈ D)) :
      PlaqBoundHS U (RegB (up h m (k + 1) 0 y) h ∪
        RegB (cPlus (up h m (k + 1) 0 y) μ h) h) ω := by
    rw [cPlus_up (Nat.succ_pos k)]
    exact hP μ y hy
  have hs : 0 ≤ Real.sqrt N * (2 * h + 1) ^ 2 * ω := by positivity
  have hQ := firstQ_D0L_on_bondsIn a (U := U) D fun μ y hy ↦
    ⟨goodAt_of_plaqBoundHS hU ((hP μ y hy).mono Set.subset_union_left le_rfl) hc,
     goodAt_of_plaqBoundHS hU ((hP μ y hy).mono Set.subset_union_right le_rfl) hc,
     loopsGood_of_plaqBoundHS hU (hbox μ y hy) (by nlinarith)⟩
  intro f μ z
  obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ h m k 0)).surjective z
  intro hz
  have hin := (loopsIn_of_plaqBoundHS hU hω (hbox μ y hz)).mono
    (inN' := Average.InBall r) fun _ hw ↦ hw.trans hr
  rw [hQ f μ _ hz, Site.castEquiv_apply, D0L_apply, D0L_apply, D0, D0, Dfw, Dfw,
    firstAverage, firstAverage, Config.cast_apply_cast, Config.cast_apply_cast,
    Mcfg_apply_eq_avgM_of_loopsIn hin hlog,
    Mcfg_apply_eq_avgM_of_loopsIn loopsIn_true (fun _ _ ↦ rfl)]

variable (U) (A : Form0 N (nn h m (k + 1) 0)) (y : Site (nn h m (k + 1) 1)) (x : Pts h)

/-- The value of the lifted source on a block, Supplement `prop:scalar-defect`. -/
theorem scalarBoundarySource_apply_ofs :
    scalarBoundarySource U D a A (ofs (up h m (k + 1) 0 y) (offP h x)) =
      Ad (trans U (up h m (k + 1) 0 y) h x)⁻¹
        (boundaryMass a D (firstQp U A) (y.cast (nn_succ_succ h m k 0))) := by
  rw [scalarBoundarySource, firstLift_apply, blockLift_apply_ofs (Nat.succ_pos k)]
  rfl

/-- Only blocks of inside endpoints of crossing bonds contribute (Supplement
`prop:scalar-defect`). No regularity of the field is required here. -/
theorem scalarBoundarySource_eq_zero
    (hy : boundaryDegree D (y.cast (nn_succ_succ h m k 0)) = 0) :
    scalarBoundarySource U D a A (ofs (up h m (k + 1) 0 y) (offP h x)) = 0 := by
  rw [scalarBoundarySource_apply_ofs]
  simp [boundaryMass, hy, Ad]

/-- The sharp blockwise estimate for the boundary term (Supplement `prop:scalar-defect`).
Only the transports of the block of `y` need to be unitary. -/
theorem norm_scalarBoundarySource_le
    (ht : ∀ p : Pts h, (trans U (up h m (k + 1) 0 y) h p : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {M : ℝ}
    (hA : ∀ p : Pts h, ‖A (ofs (up h m (k + 1) 0 y) (offP h p))‖ ≤ M) :
    ‖scalarBoundarySource U D a A (ofs (up h m (k + 1) 0 y) (offP h x))‖ ≤
      8 * (‖a‖⁻¹) ^ 2 * M := by
  have hQ : ‖firstQp U A (y.cast (nn_succ_succ h m k 0))‖ ≤ M := by
    rw [firstQp_apply, Form0.castₗ_apply_cast, QpStep_apply, blockAvg, ← Nat.cast_pow]
    refine norm_inv_smul_sum_le (by positivity) (by rw [card_univ, card_pts]) fun p _ ↦ ?_
    rw [SupportCont.opNorm_Ad_unitary (ht p)]
    exact hA p
  rw [scalarBoundarySource_apply_ofs,
    SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (ht x)),
    boundaryMass, norm_smul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, mul_comm 8]
  have hd : (boundaryDegree D (y.cast (nn_succ_succ h m k 0)) : ℝ) ≤ 8 := by
    exact_mod_cast boundaryDegree_le D _
  gcongr

end SequenceOperators

namespace MultiscaleAverages

variable {V : Config N (nn h m k j)} {D : Set (Site (nn h m k (j + 1)))}
  {μ : Fin 4} {s : Site (nn h m k j)}

/-- The transpose at a bond only reads coarse bonds whose boxes contain it
(Supplement `lem:average-square`). -/
theorem QstepT_apply_congr (hj : j < k) (V : Config N (nn h m k j))
    {Z Z' : Form1 N (nn h m k (j + 1))}
    (he : ∀ κ y, BoxBond (up h m k j y) h κ μ s → Z κ y = Z' κ y) :
    QstepT h m k j V Z μ s = QstepT h m k j V Z' μ s := by
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, sub_eq_zero, ntr_mul_QstepT, ntr_mul_QstepT]
  congr 1
  refine sum_congr rfl fun κ _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hb : BoxBond (up h m k j y) h κ μ s
  · rw [he κ y hb]
  · rw [Qstep_apply_eq_zero hj V, zero_mul, zero_mul]
    exact fun ν z hz ↦ (single1_apply ..).trans
      (ite_eq_right fun ⟨hν, hs⟩ ↦ hb (hν ▸ hs ▸ hz))

/-- A bond read by no interior average contributes only the negative fine term to
Supplement `prop:scalar-defect`. No chart is needed at such a bond. -/
theorem scalarDefect1_apply_of_no_interior (hj : j < k) (V : Config N (nn h m k j))
    (Y : Form1 N (nn h m k j))
    (ho : ∀ κ y, BoxBond (up h m k j y) h κ μ s → (κ, y) ∉ Form1.bondsIn (· ∈ D)) :
    scalarDefect1 V D Y μ s = -Y μ s := by
  have hzero := QstepT_apply_congr hj V
    (Z := Form1.restrictOn (· ∈ D) (Qstep h m k j V Y)) (Z' := 0) (μ := μ) (s := s)
    fun κ y hb ↦ Form1.restrictOn_apply_of_notMem _ (ho κ y hb)
  rw [scalarDefect1, Pi.sub_apply, Pi.sub_apply, hzero, map_zero, Pi.zero_apply,
    Pi.zero_apply, zero_sub]

/-- Covariance of the restricted transpose in Supplement `prop:scalar-defect`. It suffices
that the forward map intertwines on the retained bonds and that the two coarse inputs agree
there after gauge transformation. -/
theorem QstepT_restrictOn_gauge (u : Site (nn h m k j) → GLN)
    (hQ : ∀ B κ y, (κ, y) ∈ Form1.bondsIn (· ∈ D) →
      Qstep h m k j (V.gauge u) (AdF1 u B) κ y =
        Ad (u (up h m k j y)) (Qstep h m k j V B κ y))
    {Z Z' : Form1 N (nn h m k (j + 1))}
    (hZ : ∀ κ y, (κ, y) ∈ Form1.bondsIn (· ∈ D) → Z' κ y = Ad (u (up h m k j y)) (Z κ y)) :
    QstepT h m k j (V.gauge u) (Form1.restrictOn (· ∈ D) Z') =
      AdF1 u (QstepT h m k j V (Form1.restrictOn (· ∈ D) Z)) := by
  refine sub_eq_zero.mp ((pairForm1_nondegenerate (N := N) (n := nn h m k j) one_pos).1 _ ?_)
  intro X
  obtain ⟨B, rfl⟩ : ∃ B, AdF1 u B = X := by
    refine ⟨AdF1 (fun z ↦ (u z)⁻¹) X, ?_⟩
    funext μ s
    simp only [AdF1, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SFBounds.pairForm1_AdF1,
    pairForm1_QstepT, pairForm1_QstepT, pairForm1_apply, pairForm1_apply, pair1, pair1]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [pair0, pair0]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (κ, y) ∈ Form1.bondsIn (· ∈ D)
  · rw [Form1.restrictOn_apply_of_mem _ hy, Form1.restrictOn_apply_of_mem _ hy,
      hQ B κ y hy, hZ κ y hy, ntr_Ad_mul, Ad_inv_Ad]
  · rw [Form1.restrictOn_apply_of_notMem _ hy, Form1.restrictOn_apply_of_notMem _ hy,
      zero_mul, zero_mul]

/-- Gauge reduction in the proof of Supplement `prop:scalar-defect`, by Core
`prop:relative-average` (ii). Only the centres of the retained blocks need a unitary
change of gauge, and only the retained coarse bonds need regularity. -/
theorem scalarDefect1_gauge (hj : j < k) (u : Site (nn h m k j) → GLN)
    (hu : ∀ y ∈ D, (u (up h m k j y) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hreg : ∀ κ y, (κ, y) ∈ Form1.bondsIn (· ∈ D) → GoodAt V (up h m k j y) h ∧
      GoodAt V (up h m k j (y + unit _ κ)) h ∧ LoopsGood V (up h m k j y) κ h)
    (Y : Form1 N (nn h m k j)) :
    scalarDefect1 (V.gauge u) D (AdF1 u Y) = AdF1 u (scalarDefect1 V D Y) := by
  have hQ (B : Form1 N (nn h m k j)) (κ : Fin 4) (y : Site (nn h m k (j + 1)))
      (hy : (κ, y) ∈ Form1.bondsIn (· ∈ D)) :
      Qstep h m k j (V.gauge u) (AdF1 u B) κ y =
        Ad (u (up h m k j y)) (Qstep h m k j V B κ y) := by
    obtain ⟨hg, hg', hl⟩ := hreg κ y hy
    have hAd (z : Site (nn h m k (j + 1))) (hz : z ∈ D) (X : Mat) :
        ‖Ad (u (up h m k j z)) X‖ ≤ 2 * ‖X‖ := by
      rw [SupportCont.opNorm_Ad_unitary (hu z hz)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
    have he := cPlus_up hj y κ
    rw [Qstep_apply, Qstep_apply]
    exact Qlin_gauge u hg (he.symm ▸ hg') hl (hAd y hy.1) (by rw [he]; exact hAd _ hy.2) B
  rw [scalarDefect1, scalarDefect1, QstepT_restrictOn_gauge u hQ (hQ Y)]
  funext μ s
  simp only [AdF1, Pi.sub_apply, Ad_sub]

/-- On an interior stencil the source is the unrestricted square minus the identity
(Supplement `prop:scalar-defect`). -/
theorem scalarDefect1_apply_of_interior (hj : j < k) (V : Config N (nn h m k j))
    (Y : Form1 N (nn h m k j))
    (hi : ∀ κ y, BoxBond (up h m k j y) h κ μ s → (κ, y) ∈ Form1.bondsIn (· ∈ D)) :
    scalarDefect1 V D Y μ s = QstepT h m k j V (Qstep h m k j V Y) μ s - Y μ s := by
  exact congrArg (· - Y μ s) (QstepT_apply_congr hj V (Z := Form1.restrictOn (· ∈ D)
    (Qstep h m k j V Y)) fun κ y hb ↦ Form1.restrictOn_apply_of_mem _ (hi κ y hb))

/-- Interior bound of Supplement `prop:scalar-defect` from `lem:average-square`. -/
theorem exists_norm_scalarDefect1_le_of_interior (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (A Y : Form1 N (nn h m k j))
        (D : Set (Site (nn h m k (j + 1)))) (μ : Fin 4)
        (s : Site (nn h m k j)) {δ K M : ℝ}, 0 ≤ δ → δ ≤ c → 0 ≤ M →
      HasChartOnReadingBoxes V A μ s δ →
      (∀ κ y, BoxBond (up h m k j y) h κ μ s → (κ, y) ∈ Form1.bondsIn (· ∈ D)) →
      (∀ z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y μ z - Y μ s‖ ≤ K) →
      (∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y ν z‖ ≤ M) →
      ‖scalarDefect1 V D Y μ s‖ ≤ K + C * δ * M := by
  obtain ⟨c, C, hc, hC, hs⟩ := exists_norm_QstepT_Qstep_sub_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn V A Y D μ s δ K M hδ hδc hM hV hi hK hY
  rw [scalarDefect1_apply_of_interior hj V Y hi]
  exact hs hj hn V A Y μ s hδ hδc hM hV hK hY

/-- The bound without oscillation of Supplement `prop:scalar-defect`, including boundary
bonds. The reading boxes have diameter at most `2L - 1` in fine units. -/
theorem exists_norm_scalarDefect1_le_of_lt (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (A Y : Form1 N (nn h m k j))
        (D : Set (Site (nn h m k (j + 1)))) (μ : Fin 4)
        (s : Site (nn h m k j)) {δ M : ℝ}, 0 ≤ δ → δ ≤ c → 0 ≤ M →
      HasChartOnReadingBoxes V A μ s δ →
      (∀ ν z, dinf z s < 2 * (2 * h + 1) → ‖Y ν z‖ ≤ M) →
      ‖scalarDefect1 V D Y μ s‖ ≤ C * M := by
  obtain ⟨c, C, hc, hC, hpert⟩ := exists_norm_Qlin_sub_Qlin_one_le N h
  refine ⟨c, 1 + (1 + C * c) * (1 + 8 * N * (2 * h + 1 : ℕ) ^ 4 * (C * c)),
    hc, by positivity, ?_⟩
  intro m k j hj hn V A Y D μ s δ M hδ hδc hM hV hY
  let Z := Form1.restrictOn (· ∈ D) (Qstep h m k j V Y)
  have hE (κ : Fin 4) (y : Site (nn h m k (j + 1)))
      (hb : BoxBond (up h m k j y) h κ μ s) (B : Form1 N (nn h m k j)) {R : ℝ} (hR : 0 ≤ R)
      (hB : ∀ ν z, BoxBond (up h m k j y) h κ ν z → ‖B ν z‖ ≤ R) :
      ‖Qstep h m k j V B κ y - Qstep h m k j 1 B κ y‖ ≤ C * c * R :=
    (hpert hn V A B _ κ hδ hδc hR (hV κ y hb) hB).trans (by gcongr)
  have hZ (κ : Fin 4) (y : Site (nn h m k (j + 1))) (hb : BoxBond (up h m k j y) h κ μ s) :
      ‖Z κ y‖ ≤ (1 + C * c) * M := by
    have h₁ : ‖Qstep h m k j 1 Y κ y‖ ≤ M := by
      rw [Qstep_one_apply_sum]
      refine norm_inv_smul_sum_le (by positivity) (by simp [Pts, pow_succ]) fun p hp ↦ hY _ _ ?_
      exact (dinf_le_of_inBoxB (line_mem_box hj y κ p.1 (mem_range.1 (mem_product.1 hp).2))
        hb.1).trans_lt (by omega)
    have h₂ := hE κ y hb Y hM fun ν z hz ↦
      hY ν z ((dinf_le_of_inBoxB hz.1 hb.1).trans_lt (by omega))
    unfold Z
    rw [Form1.restrictOn_apply]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [add_mul, one_mul]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h₁ h₂)
  have hT : ‖QstepT h m k j 1 Z μ s‖ ≤ (1 + C * c) * M := by
    rw [QstepT_one_apply hj]
    exact norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t ht ↦
      hZ _ _ (boxBond_blockIndex_sub hj μ s (mem_range.1 ht))
  have hT' := norm_QstepT_sub_QstepT_one_le hj (V := V) (μ := μ) (s := s) (ε := C * c)
    (by positivity) (by positivity) (fun κ y hb X ↦
      hE κ y hb _ (norm_nonneg X) fun ν z _ ↦ norm_single1_apply_le μ s X ν z) hZ
  have hs := hY μ s (by rw [dinf_self]; omega)
  change ‖QstepT h m k j V Z μ s - Y μ s‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hT hT')) hs).trans_eq (by ring))

/-- The bound without oscillation of Supplement `prop:scalar-defect`, including boundary
bonds. Deleting terms of the mean cannot enlarge the supremum bound. -/
theorem exists_norm_scalarDefect1_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (A Y : Form1 N (nn h m k j))
        (D : Set (Site (nn h m k (j + 1)))) (μ : Fin 4)
        (s : Site (nn h m k j)) {δ M : ℝ}, 0 ≤ δ → δ ≤ c → 0 ≤ M →
      HasChartOnReadingBoxes V A μ s δ →
      (∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y ν z‖ ≤ M) →
      ‖scalarDefect1 V D Y μ s‖ ≤ C * M := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_norm_scalarDefect1_le_of_lt N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn V A Y D μ s δ M hδ hδc hM hV hY
  exact hb hj hn V A Y D μ s hδ hδc hM hV fun ν z hz ↦ hY ν z hz.le

/-- Removing the transports from the Hölder quotient in Supplement `prop:scalar-defect`.
Here `a` is the fine spacing. Only one shortest path in the cube per comparison is needed. -/
theorem norm_sub_le_of_transport_holder [NeZero n] {U : Config N n}
    {Y : Form0 N n} {s z : Site n} {δ a ℓ H M β : ℝ} {L : ℕ} (hz : dinf z s ≤ 2 * L)
    (hδ : 0 ≤ δ) (hc : δ ≤ 1 / 32) (ha : 0 ≤ a) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hM : ‖Y z‖ ≤ M)
    {γ : List (Bond n)} (hγ : Transports.IsShortest s z γ)
    (hU : ∀ b ∈ γ, (U b.dir b.posCoord.2 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hA : ∀ b ∈ γ, ∃ X : Mat,
      U b.dir b.posCoord.2 = expU (Complex.I • X) ∧ ‖X‖ ≤ δ)
    (hY : ‖Ad (U.hol γ) (Y z) - Y s‖ ≤ H * ((d1 s z : ℝ) * a / ℓ) ^ β) :
    ‖Y z - Y s‖ ≤ 8 * H * (a * L / ℓ) ^ β + 24 * L * δ * M := by
  have hd : (d1 s z : ℝ) ≤ 8 * L := by
    rw [dinf_comm] at hz
    exact_mod_cast (d1_le_four_dinf s z).trans (by omega : 4 * dinf s z ≤ 8 * L)
  have ht : ‖Ad (U.hol γ) (Y z) - Y z‖ ≤ (d1 s z : ℝ) * (3 * δ * M) := by
    refine norm_transport_sub_le_of_forall_bond (G := RetainedUnit.unitaryGauge)
      (V := U) (f := fun _ ↦ Y z) hγ hU fun b hb ↦ ?_
    obtain ⟨X, he, hx⟩ := hA b hb
    rw [he]
    exact (norm_Ad_expU_sub_le_three (hx.trans hc) _).trans (by gcongr)
  have hd' : ((d1 s z : ℝ) * a / ℓ) ^ β ≤ 8 * (a * L / ℓ) ^ β := by
    calc
      _ ≤ (8 * (a * L / ℓ)) ^ β := by
        apply Real.rpow_le_rpow (by positivity) _ hβ
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd ha) hℓ.le).trans_eq
          (by ring)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hβ')
          (by positivity)
  have hM' := (norm_nonneg _).trans hM
  refine (norm_sub_le_norm_sub_add_norm_sub (Y z) (Ad (U.hol γ) (Y z)) (Y s)).trans ?_
  rw [norm_sub_rev (Y z)]
  exact (add_le_add (ht.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
    (hY.trans (mul_le_mul_of_nonneg_left hd' hH))).trans_eq (by ring)

/-- The interior shell estimate of Supplement `prop:scalar-defect`. The multiple `M` bounds
both the gradient and its scaled Hölder quotient at `ℓ = L^p a₀`. As in Core `eq:holder`,
only distinct sites within `L^(p+1)` steps are compared using a path. At larger distances
`d₁ ≤ 8L` gives `L^p < 8`, so the supremum bound suffices. Unitarity of the fine field is
only required along the comparison paths. -/
theorem exists_norm_scalarDefect1_le_of_holder (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (A Y : Form1 N (nn h m k j))
        (D : Set (Site (nn h m k (j + 1)))) (μ : Fin 4)
        (s : Site (nn h m k j)) {δ M a ℓ β : ℝ} (p : ℕ),
      0 ≤ δ → δ ≤ c → 0 ≤ M → 0 < a → ℓ = a * (2 * h + 1 : ℕ) * (2 * h + 1 : ℕ) ^ p →
      δ ≤ (((2 * h + 1 : ℕ) : ℝ) ^ p)⁻¹ → 0 ≤ β → β ≤ 1 →
      HasChartOnReadingBoxes V A μ s δ →
      (∀ κ y, BoxBond (up h m k j y) h κ μ s → (κ, y) ∈ Form1.bondsIn (· ∈ D)) →
      (∀ ν z, dinf z s ≤ 2 * (2 * h + 1) → ‖Y ν z‖ ≤ M) →
      (∀ z, dinf z s ≤ 2 * (2 * h + 1) → s ≠ z → d1 s z ≤ (2 * h + 1) ^ (p + 1) →
        ∃ γ, Transports.IsShortest s z γ ∧
        (∀ b ∈ γ, (V b.dir b.posCoord.2 : Matrix (Fin N) (Fin N) ℂ) ∈
          Matrix.unitaryGroup (Fin N) ℂ ∧ ∃ X : Matrix (Fin N) (Fin N) ℂ,
          V b.dir b.posCoord.2 = expU (Complex.I • X) ∧ ‖X‖ ≤ δ) ∧
        ‖Ad (V.hol γ) (Y μ z) - Y μ s‖ ≤ M * ((d1 s z : ℝ) * a / ℓ) ^ β) →
      ‖scalarDefect1 V D Y μ s‖ ≤ C * (((2 * h + 1 : ℕ) : ℝ) ^ (-(β * p))) * M := by
  obtain ⟨c, C, hc, hC, hs⟩ := exists_norm_scalarDefect1_le_of_interior N h
  refine ⟨min c (1 / 32), 16 + 24 * (2 * h + 1 : ℕ) + C, by positivity, by positivity, ?_⟩
  intro m k j hj hn V A Y D μ s δ M a ℓ β p hδ hδc hM ha hℓ hd hβ hβ' hV hi hY hH
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast Nat.succ_pos (2 * h)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hℓ' : 0 < ℓ := by rw [hℓ]; positivity
  have hr : a * L / ℓ = (L ^ p)⁻¹ := by
    change ℓ = a * L * L ^ p at hℓ
    rw [hℓ, div_mul_eq_div_div, div_self (by positivity), one_div]
  have hp : (L ^ p)⁻¹ ≤ ((L ^ p)⁻¹) ^ β :=
    Real.self_le_rpow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) hβ'
  have hK (z : Site (nn h m k j)) (hz : dinf z s ≤ 2 * (2 * h + 1)) :
      ‖Y μ z - Y μ s‖ ≤ 16 * M * (a * L / ℓ) ^ β + 24 * L * δ * M := by
    by_cases he : s = z
    · rw [he, sub_self, norm_zero]
      positivity
    by_cases hd₁ : d1 s z ≤ (2 * h + 1) ^ (p + 1)
    · obtain ⟨γ, hγ, hA, htr⟩ := hH z hz he hd₁
      refine (norm_sub_le_of_transport_holder hz hδ (le_min_iff.mp hδc).2 ha.le hℓ' hM
        hβ hβ' (hY μ z hz) hγ (fun b hb ↦ (hA b hb).1) (fun b hb ↦ (hA b hb).2) htr).trans ?_
      gcongr
      norm_num
    -- The comparison exceeds the Hölder radius, so even the trivial oscillation suffices.
    have hsmall : L ^ p < 8 := by
      have hd₁' : (2 * h + 1) ^ (p + 1) < 8 * (2 * h + 1) :=
        (lt_of_not_ge hd₁).trans_le ((d1_le_four_dinf s z).trans (by rw [dinf_comm]; omega))
      rw [pow_succ] at hd₁'
      unfold L
      exact_mod_cast Nat.lt_of_mul_lt_mul_right hd₁'
    have hscale : 1 ≤ 8 * ((L ^ p)⁻¹) ^ β :=
      calc
        _ = L ^ p * (L ^ p)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ _ := mul_le_mul hsmall.le hp (by positivity) (by norm_num)
    have hsum := (norm_sub_le _ _).trans (add_le_add (hY μ z hz)
      (hY μ s (by rw [dinf_self]; exact Nat.zero_le _)))
    rw [hr]
    refine hsum.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ M + M) hscale).trans_eq (by ring)
  refine (hs hj hn V A Y D μ s hδ (le_min_iff.mp hδc).1 hM hV hi hK hY).trans ?_
  have hd' : δ ≤ ((L ^ p)⁻¹) ^ β := hd.trans hp
  rw [hr, Real.rpow_neg (by positivity), mul_comm β, Real.rpow_natCast_mul (by positivity),
    ← Real.inv_rpow (by positivity)]
  exact (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by positivity)) hM))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hC) hM)).trans_eq (by ring)

end MultiscaleAverages

end CoreLean
