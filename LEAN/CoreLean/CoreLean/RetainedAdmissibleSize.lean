module

public import CoreLean.RetainedAdmissibleBlockChart
public import CoreLean.RetainedInteriorAveragesStep
public import CoreLean.RetainedGaugedBoundChart
public import CoreLean.MovedTransports
public import CoreLean.CubeGaugeArith

@[expose] public section

/-! The quantitative bound for the admissible transformation of a small field. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage
open PairConcrete AverageHolo LatticePaths WalkLocal RetainedInteriorParentChain BlockPaths
  SFBounds AxialStraightLattice BoxGeometry LevelsBridge RegularAverages LatticeKappa
open RetainedGaugedBound RetainedCloseTransports
open SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

/-- The physical block spacing times the supremum over positive fine
bonds with both endpoints in the determining block. -/
def admissibleBlockFieldSize (S : SeqDom) (p : BPt S) (A : Forms[S]) : ℝ :=
  sp S.L S.k p.val.1 * sSup {r : ℝ | ∃ (μ : Fin 4) (x : Fine[S]),
    S.ef x ∈ S.Δy p.val ∧ S.ef (x + unit _ μ) ∈ S.Δy p.val ∧ r = ‖A μ x‖}

/-- The three bounds of `lem:admissible-size` at a fine point. -/
def AdmissibleTransformationSizeAt (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (C₁ t : ℝ) (x : Fine[S]) : Prop :=
  let u := admissibleTransformation S .mean U₀ (moveC U₀ (aC S • A)) x
  ‖(u : Mat) - 1‖ ≤ 4 * C₁ * t ∧ ‖(u⁻¹ : GLN) - (1 : Mat)‖ ≤ 8 * C₁ * t ∧
    ∀ X : Mat, ‖Ad u X‖ ≤ 2 * ‖X‖ ∧ ‖Ad u⁻¹ X‖ ≤ 2 * ‖X‖

/-- The physical small-field statement of `lem:admissible-size`, with
constants chosen at fixed (L=2h+1) and gauge group. -/
def AdmissibleSizeEstimate (G : GaugeGroup N) (h : ℕ) (cSmall C₁ : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h → 11 ≤ S.L →
    2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ (U₀ : Cfg[S]) (A : Forms[S]) (α : ℝ), 0 ≤ α →
      (S.L : ℝ) ^ 2 * α ≤ cSmall → IsGField G U₀ →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ μ x, A μ x ∈ G.lieC) →
      (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall) →
      ∀ (p : BPt S), 1 ≤ p.val.1 →
        let t := admissibleBlockFieldSize S p A
        16 * C₁ * t ≤ 1 →
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val → AdmissibleTransformationSizeAt S U₀ A C₁ t x

private def dressedAdmissibleTransformation (S : SeqDom) (U₀ W : Cfg[S])
    (j : ℕ) (x : Level[S,j]) : GLN :=
  admissibleTransformation S .mean U₀ W (liftSite[S] j x) *
    (admissibleFactorData S .mean U₀ W j).2 x

private theorem dressedAdmissibleTransformation_top (S : SeqDom) (U₀ W : Cfg[S])
    (p : BPt S) (y : Level[S,p.val.1]) (hy : levelPoint S p.val.1 y ∈ S.Δy p.val) :
    dressedAdmissibleTransformation S U₀ W p.val.1 y = 1 := by
  have h := at_top_eq_centre S p y hy
  subst y
  rw [dressedAdmissibleTransformation, admissibleTransformation_top, inv_mul_cancel]

private theorem dressedAdmissibleTransformation_step (S : SeqDom) (U₀ W : Cfg[S])
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (x : Level[S,j])
    (hx : levelPoint S j x ∈ S.Δy p.val) :
    let y := parent S j x
    let z := embedSite[S] j y
    let w := parentCoordinate S j x
    let F := admissibleFactorData S .mean U₀ W j
    let U := blockTransport .mean (averaged S U₀ j) z (hS S) w
    let P := blockTransport .mean F.1 z (hS S) w * U⁻¹
    let v := admissibleStepFactor S .mean U₀ j F.1 y
    BlockTransportGaugeDomain .mean F.1 F.2 z (hS S) →
    dressedAdmissibleTransformation S U₀ W j x =
      U⁻¹ * (dressedAdmissibleTransformation S U₀ W (j + 1) y * v⁻¹ * P) * U := by
  intro y z w F U P v hCov
  have hjk := hj.trans_le p.property.1
  have hy := parent_mem_determining_block S p hj x hx
  have he : x = ofs z (offP (hS S) w) := parentCoordinate_eq_ofs S hjk x
  have hRec := admissibleTransformation_chainRecursion S .mean U₀ W p hj y hy w
  let u := admissibleTransformation S .mean U₀ W
  change u (liftSite[S] j (ofs z (offP (hS S) w))) =
    U⁻¹ * u (liftSite[S] (j + 1) y) *
      blockTransport .mean (averaged S W j) z (hS S) w at hRec
  rw [← he, averaged_eq_gauge_factorData S .mean U₀ W j hjk.le,
    blockTransport_gauge _ _ _ _ _ _ hCov, ← he] at hRec
  change u (liftSite[S] j x) =
    U⁻¹ * u (liftSite[S] (j + 1) y) *
      (F.2 z * blockTransport .mean F.1 z (hS S) w * (F.2 x)⁻¹) at hRec
  change u (liftSite[S] j x) * F.2 x =
    U⁻¹ * (u (liftSite[S] (j + 1) y) * (F.2 z * v) * v⁻¹ * P) * U
  rw [hRec]
  unfold P
  group

private theorem near_one_mul_exp_bound (Y Z : Mat) {a b : ℝ}
    (ha : ‖Y - 1‖ ≤ Real.exp a - 1) (hb : ‖Z - 1‖ ≤ Real.exp b - 1) :
    ‖Y * Z - 1‖ ≤ Real.exp (a + b) - 1 := by
  have hz : ‖Z‖ ≤ Real.exp b := by
    calc
      ‖Z‖ ≤ ‖Z - 1‖ + ‖(1 : Mat)‖ := by simpa using norm_add_le (Z - 1) (1 : Mat)
      _ ≤ Real.exp b := by linarith [norm_one_mat_le (N := N)]
  rw [show Y * Z - 1 = (Y - 1) * Z + (Z - 1) by noncomm_ring]
  calc
    _ ≤ ‖Y - 1‖ * ‖Z‖ + ‖Z - 1‖ := (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ (Real.exp a - 1) * Real.exp b + (Real.exp b - 1) := by
      exact add_le_add (mul_le_mul ha hz (norm_nonneg _) ((norm_nonneg _).trans ha)) hb
    _ = _ := by rw [Real.exp_add]; ring

/-- Each step is measured in its own physical spacing, in units of the
determining block's spacing. -/
private def AdmissibleSizeStepData (S : SeqDom) (U₀ W : Cfg[S]) (p : BPt S) (C₁ t : ℝ) : Prop :=
  ∀ j < p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    let y := parent S j x
    let z := embedSite[S] j y
    let w := parentCoordinate S j x
    let F := admissibleFactorData S .mean U₀ W j
    let U := blockTransport .mean (averaged S U₀ j) z (hS S) w
    let P := blockTransport .mean F.1 z (hS S) w * U⁻¹
    let v := admissibleStepFactor S .mean U₀ j F.1 y
    BlockTransportGaugeDomain .mean F.1 F.2 z (hS S) ∧ IsU U ∧
    ∃ Y Z : Mat, v = expU (Complex.I • Y) ∧ P = expU (Complex.I • Z) ∧
      ‖Y‖ ≤ 5 * C₁ * t * ((S.L : ℝ) ^ j / (S.L : ℝ) ^ p.val.1) ∧
      ‖Z‖ ≤ 5 * C₁ * t * ((S.L : ℝ) ^ j / (S.L : ℝ) ^ p.val.1)

private theorem admissibleTransformation_near_one_of_step_data (S : SeqDom) (U₀ W : Cfg[S])
    (p : BPt S) {C₁ t : ℝ} (hL : 11 ≤ S.L) (hC₁ : 0 ≤ C₁) (ht : 0 ≤ t)
    (hSmall : 16 * C₁ * t ≤ 1) (hData : AdmissibleSizeStepData S U₀ W p C₁ t)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    ‖(admissibleTransformation S .mean U₀ W x : Mat) - 1‖ ≤ 4 * C₁ * t := by
  let L : ℝ := S.L
  have hL11 : 11 ≤ L := by
    change (11 : ℝ) ≤ (S.L : ℝ)
    exact_mod_cast hL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let q (j : ℕ) := L ^ j / L ^ p.val.1
  let D := (10 * C₁ * t) / (L - 1)
  let budget (j : ℕ) := D * (1 - q j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDsize : D ≤ C₁ * t := by
    refine (div_le_iff₀ (by linarith : 0 < L - 1)).2 ?_
    have h := mul_le_mul_of_nonneg_right (show 10 ≤ L - 1 by linarith) (mul_nonneg hC₁ ht)
    nlinarith
  have hq_nonneg (j : ℕ) : 0 ≤ q j := by dsimp [q]; positivity
  have hq_le (j : ℕ) (hj : j ≤ p.val.1) : q j ≤ 1 :=
    (div_le_one (pow_pos hLpos _)).2 (pow_le_pow_right₀ hL1 hj)
  have hq_succ (j : ℕ) : q (j + 1) = L * q j := by
    change L ^ (j + 1) / L ^ p.val.1 = L * (L ^ j / L ^ p.val.1)
    rw [pow_succ', mul_div_assoc]
  have hBudget (j : ℕ) : budget (j + 1) + 10 * C₁ * t * q j = budget j := by
    change D * (1 - q (j + 1)) + 10 * C₁ * t * q j = D * (1 - q j)
    rw [hq_succ]
    dsimp only [D]
    field_simp [show L - 1 ≠ 0 by linarith]; ring
  let P := fun j => ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
    ‖(dressedAdmissibleTransformation S U₀ W j y : Mat) - 1‖ ≤ Real.exp (budget j) - 1
  have hRec : P 0 := by
    refine Nat.decreasingInduction' (motive := P) ?_ (Nat.zero_le p.val.1) ?_
    · intro j hj _ ih y hy
      let z := embedSite[S] j (parent S j y)
      let w := parentCoordinate S j y
      let v := admissibleStepFactor S .mean U₀ j
        (admissibleFactorData S .mean U₀ W j).1 (parent S j y)
      let T := blockTransport .mean (averaged S U₀ j) z (hS S) w
      let Q := blockTransport .mean (admissibleFactorData S .mean U₀ W j).1 z (hS S) w * T⁻¹
      obtain ⟨hCov, hT, Y, Z, hv, hQ, hY, hZ⟩ := hData j hj y hy
      change IsU T at hT
      change v = expU (Complex.I • Y) at hv
      change Q = expU (Complex.I • Z) at hQ
      have hPair : ‖((v⁻¹ * Q : GLN) : Mat) - 1‖ ≤ Real.exp (10 * C₁ * t * q j) - 1 := by
        rw [hv, hQ, expU_inv, Units.val_mul, expU_val, expU_val]
        have h := norm_prod_exp_sub_one_le [-(Complex.I • Y), Complex.I • Z]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.sum_cons, List.sum_nil, add_zero, norm_neg, CoreLean.norm_I_smul] at h
        refine h.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
        change ‖Y‖ + ‖Z‖ ≤ 10 * C₁ * t * ((S.L : ℝ) ^ j / (S.L : ℝ) ^ p.val.1)
        linarith
      have hStep := dressedAdmissibleTransformation_step S U₀ W p hj y hy hCov
      change dressedAdmissibleTransformation S U₀ W j y =
        T⁻¹ * (dressedAdmissibleTransformation S U₀ W (j + 1) (parent S j y) * v⁻¹ * Q) * T at hStep
      change ‖(dressedAdmissibleTransformation S U₀ W j y : Mat) - 1‖ ≤ _
      rw [hStep]
      have hUnit := norm_conj_sub_one' (h := dressedAdmissibleTransformation S U₀ W
        (j + 1) (parent S j y) * v⁻¹ * Q) hT.inv
      rw [inv_inv] at hUnit
      rw [hUnit, mul_assoc]
      simp only [Units.val_mul]
      rw [← hBudget j]
      exact near_one_mul_exp_bound _ _ (ih _ (parent_mem_determining_block S p hj y hy)) hPair
    · intro y hy
      rw [dressedAdmissibleTransformation_top S U₀ W p y hy]
      simp [budget, q, pow_ne_zero _ hLpos.ne']
  have hFinal :
      ‖(admissibleTransformation S .mean U₀ W x : Mat) - 1‖ ≤ Real.exp (budget 0) - 1 := by
    simpa only [dressedAdmissibleTransformation, SFCov.ups, id_eq, admissibleFactorData,
      mul_one] using hRec x hx
  have hBudgetZero : 0 ≤ budget 0 := mul_nonneg hD (sub_nonneg.mpr (hq_le _ (Nat.zero_le _)))
  have hBudgetD : budget 0 ≤ D := by
    exact mul_le_of_le_one_right hD (by linarith [hq_nonneg 0])
  have hct : C₁ * t ≤ 1 := by nlinarith
  exact hFinal.trans ((exp_sub_one_le_two_mul hBudgetZero (hBudgetD.trans hDsize) hct).trans
    (by nlinarith))

private theorem admissibleTransformation_size_of_near_one [NeZero N] (S : SeqDom)
    (U₀ : Cfg[S]) (A : Forms[S]) {C₁ t : ℝ} (x : Fine[S]) (hSmall : 16 * C₁ * t ≤ 1)
    (hClose : ‖(admissibleTransformation S .mean U₀ (moveC U₀ (aC S • A)) x : Mat) - 1‖ ≤
      4 * C₁ * t) : AdmissibleTransformationSizeAt S U₀ A C₁ t x := by
  let u := admissibleTransformation S .mean U₀ (moveC U₀ (aC S • A)) x
  change ‖(u : Mat) - 1‖ ≤ _ at hClose
  have hQuarter : ‖(u : Mat) - 1‖ ≤ 1 / 4 := by linarith
  have hi := (CubeGaugeArith.norm_inv_sub_one_le (u : Mat) (hQuarter.trans (by norm_num))).2.2
  rw [Ring.inverse_unit] at hi
  have hInv : ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ 8 * C₁ * t := by linarith
  have hU : ‖(u : Mat)‖ ≤ 5 / 4 := by
    have := norm_add_le ((u : Mat) - 1) (1 : Mat)
    rw [sub_add_cancel] at this
    linarith [norm_one_mat_le (N := N)]
  have hV : ‖((u⁻¹ : GLN) : Mat)‖ ≤ 3 / 2 := by
    have := norm_add_le (((u⁻¹ : GLN) : Mat) - 1) (1 : Mat)
    rw [sub_add_cancel] at this
    linarith [norm_one_mat_le (N := N)]
  refine ⟨hClose, hInv, fun X => ⟨?_, ?_⟩⟩
  · calc
      ‖Ad u X‖ ≤ ‖(u : Mat)‖ * ‖X‖ * ‖((u⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (5 / 4) * ‖X‖ * (3 / 2) := by gcongr
      _ ≤ 2 * ‖X‖ := by linarith [norm_nonneg X]
  · calc
      ‖Ad u⁻¹ X‖ ≤ ‖((u⁻¹ : GLN) : Mat)‖ * ‖X‖ * ‖(u : Mat)‖ := by
        simp only [Ad, inv_inv]
        exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (3 / 2) * ‖X‖ * (5 / 4) := by gcongr
      _ ≤ 2 * ‖X‖ := by linarith [norm_nonneg X]

/-- The fine-lattice centre of a determining block has the same scale and
the same fine sites as the physical block. -/
theorem determiningBlock_fine_centre (S : SeqDom) (p : BPt S) :
    ∃ y : Bp S, S.ef y.val = p.val.2 ∧ S.toDomSeq.sc y.val = p.val.1 ∧
      ∀ x : Fine[S], S.ef x ∈ S.Δy p.val → bc S.toDomSeq x = y.val := by
  let n := p.val.1
  obtain ⟨y, hy⟩ :
      p.val.2 ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
    exact T_zero_of_mem S p.property.2.1.2
  change S.ef y = p.val.2 at hy
  have hLat : Blocks.InLat S.L n y := by
    apply (inLat_iff S.Lpos (N0_eq S) y).2
    change S.ef y ∈ S.TL n
    rw [hy]
    exact p.property.2.1.2
  have hyΩ : S.ef y ∈ S.Ω n := by rw [hy]; exact p.property.2.1.1
  have hScale : S.toDomSeq.sc y = n := by
    have h₁ : n ≤ S.toDomSeq.sc y := ((S.toDomSeq).mem_iff y n).1
      (S.mem_toDomSeq_Ω.2 hyΩ)
    have h₂ : ¬ (n + 1 ≤ S.toDomSeq.sc y) := fun h => p.property.2.2
      (by rw [← hy]; exact S.mem_toDomSeq_Ω.1 (((S.toDomSeq).mem_iff y (n + 1)).2 h))
    omega
  have hDet : y ∈ SmallFieldBlocks.detB S.toDomSeq := (mem_detB_iff_inLat S y).2
    (by rw [hScale]; exact hLat)
  refine ⟨⟨y, hDet⟩, hy, hScale, ?_⟩
  intro x hx
  have hBlk : x ∈ SmallFieldBlocks.Blk S.toDomSeq n y := (mem_Blk_iff S p.property.1 hLat x).2
    (by simpa only [hy] using hx)
  exact bc_of_mem_blk S.toDomSeq hDet (by rwa [hScale])

/-- The fine sites of a determining block have its physical spacing. -/
theorem determiningBlock_local_spacing (S : SeqDom) (p : BPt S) (x : Fine[S])
    (hx : S.ef x ∈ S.Δy p.val) : vectorBlockSpacing S x = sp S.L S.k p.val.1 := by
  obtain ⟨y, _, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  have hs : S.toDomSeq.sc x = p.val.1 := by rw [← sc_bc, hCentre x hx, hScale]
  simp only [vectorBlockSpacing, sp, hs, a0]
  exact mul_comm _ _

theorem admissibleBlockFieldSize_bounds (S : SeqDom) (p : BPt S) (A : Forms[S])
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ) :
    0 ≤ admissibleBlockFieldSize S p A ∧ admissibleBlockFieldSize S p A ≤ ρ ∧
    ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
      sp S.L S.k p.val.1 * ‖A μ x‖ ≤ admissibleBlockFieldSize S p A := by
  let a := sp S.L S.k p.val.1
  let terms : Set ℝ := {r : ℝ | ∃ (μ : Fin 4) (x : Fine[S]),
    S.ef x ∈ S.Δy p.val ∧ S.ef (x + unit _ μ) ∈ S.Δy p.val ∧ r = ‖A μ x‖}
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hAll : ∀ z ∈ terms, 0 ≤ z ∧ z ≤ ρ / a := by
    rintro z ⟨μ, x, hx, _, rfl⟩
    refine ⟨norm_nonneg _, (le_div_iff₀ ha).2 ?_⟩
    change ‖A μ x‖ * sp S.L S.k p.val.1 ≤ ρ
    rw [mul_comm, ← determiningBlock_local_spacing S p x hx]
    exact hA μ x
  have hBound : BddAbove terms := ⟨ρ / a, fun _ hz => (hAll _ hz).2⟩
  have hSup : 0 ≤ sSup terms ∧ sSup terms ≤ ρ / a := by
    rcases terms.eq_empty_or_nonempty with hEmpty | ⟨z, hz⟩
    · rw [hEmpty, Real.sSup_empty]
      exact ⟨le_rfl, div_nonneg hρ ha.le⟩
    · exact ⟨(hAll _ hz).1.trans (le_csSup hBound hz),
        csSup_le ⟨z, hz⟩ fun u hu => (hAll u hu).2⟩
  change 0 ≤ a * sSup terms ∧ a * sSup terms ≤ ρ ∧ _
  refine ⟨mul_nonneg ha.le hSup.1, ?_, fun μ x hx hx' => ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).1 hSup.2
  · exact mul_le_mul_of_nonneg_left (le_csSup hBound ⟨μ, x, hx, hx', rfl⟩) ha.le

/-- The scaled plaquette bound on the fine averaging region of a determining block. -/
def DeterminingBlockPlaquetteChart (S : SeqDom) (p : BPt S) (U₀ : Cfg[S]) (α : ℝ) : Prop :=
    ∃ c : Fin 4 → ℤ,
      baseOf (hS S) S.mT S.k c p.val.1 p.val.1 = crd S p.val.1 p.val.2 ∧
      let n := p.val.1
      let h := hS S
      let b := baseOf h S.mT S.k c n
      ∀ μ ν z, Lat (Lz h) 0 z → Rg h n 0 0 z →
        Rg h n 0 0 (z + Pi.single μ 1) → Rg h n 0 0 (z + Pi.single ν 1) →
        Rg h n 0 0 (z + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U₀ μ ν (img h (b 0) 0 z) : Mat) - 1) ≤
          ((S.L : ℝ) ^ 2 * α) * ((Lreal[h] ^ 2)⁻¹) ^ n

/-- Only plaquettes in the averaging region's support and preceding layer enter the chart. -/
theorem determiningBlock_chart_plaquettes_local (S : SeqDom) (p : BPt S) (hj : 1 ≤ p.val.1)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U₀ : Cfg[S]) {α : ℝ} (hα : 0 ≤ α) (W : Set Fine[S])
    (hCover : ∀ x : Fine[S], S.ef x ∈ S.Ω (p.val.1 - 1) →
      dist (S.ef x) p.val.2 ≤ 2 * sp S.L S.k p.val.1 → x ∈ W)
    (hP : ∀ μ ν x, μ ≠ ν → PlaqIn (W ∩ (S.ef ⁻¹' S.Ω (p.val.1 - 1))) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (p.val.1 - 1)) ^ 2) :
    DeterminingBlockPlaquetteChart S p U₀ α := by
  let n := p.val.1
  let h := hS S
  obtain ⟨y, hy⟩ :
      p.val.2 ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (N0_eq S)]
    exact T_zero_of_mem S p.property.2.1.2
  change S.ef y = p.val.2 at hy
  have hLat : Blocks.InLat S.L n y := by
    apply (inLat_iff S.Lpos (N0_eq S) y).2
    change S.ef y ∈ S.TL n
    rw [hy]
    exact p.property.2.1.2
  have hyΩ : y ∈ S.toDomSeq.Ω n := by
    apply S.mem_toDomSeq_Ω.2
    rw [hy]
    exact p.property.2.1.1
  let c := c0Of S hLat
  let b := baseOf h S.mT S.k c n
  have hBase : b 0 = y := baseOf_zero S hLat
  refine ⟨c, ?_, ?_⟩
  · exact (crd_ef S p.property.1 hLat).symm.trans (congrArg (crd S n) hy)
  · intro n' h' b' μ ν z _ hz hzμ hzν hzμν
    by_cases hDiag : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    have hOn (w : Fin 4 → ℤ) (hw : Rg h n 0 0 w) :
        img h (b 0) 0 w ∈ W ∩ (S.ef ⁻¹' S.Ω (n - 1)) := by
      let x := img h (b 0) 0 w
      have hScale : n ≤ S.toDomSeq.sc x + 1 := by
        dsimp only [x]
        rw [hBase, SFBounds.img_zero]
        exact region_scale_gen hRM hyΩ w hw
      have hxΩ : S.ef x ∈ S.Ω (n - 1) :=
        S.mem_toDomSeq_Ω.1 (((S.toDomSeq).mem_iff x (n - 1)).2 (by omega))
      have hDistance : Blocks.dinf x y ≤ 2 * S.L ^ n := by
        dsimp only [x]
        rw [hBase, SFBounds.img_zero]
        exact region_dinf_le_two_scale S y w hw
      have hDistReal : (Blocks.dinf x y : ℝ) ≤ 2 * (S.L : ℝ) ^ n := by
        exact_mod_cast hDistance
      have hDist : dist (S.ef x) p.val.2 ≤ 2 * sp S.L S.k n := by
        rw [← hy, dist_eq_norm]
        change ‖Lattices.emb S.L S.k S.mT x - Lattices.emb S.L S.k S.mT y‖ ≤ _
        rw [norm_emb_sub S.Lpos (N0_eq S) x y]
        change (Blocks.dinf x y : ℝ) * a0 S ≤ 2 * ((S.L : ℝ) ^ n * a0 S)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hDistReal (a0_pos S).le
      exact ⟨hCover x hxΩ hDist, hxΩ⟩
    have hNext (w : Fin 4 → ℤ) (i : Fin 4) : img h (b 0) 0 (w + Pi.single i 1) =
        img h (b 0) 0 w + unit _ i := by
      simpa only [pow_zero, one_smul] using (img_unit (b 0) (x := w) (k := 0)
        (by intro i; simp) i).symm
    have hPla : PlaqIn (W ∩ (S.ef ⁻¹' S.Ω (n - 1))) μ ν (img h (b 0) 0 z) := by
      refine ⟨hOn z hz, ?_, ?_, ?_⟩
      · rw [← hNext]; exact hOn _ hzμ
      · rw [← hNext]; exact hOn _ hzν
      · rw [← hNext, ← hNext]; exact hOn _ hzμν
    have hRatio : a0 S / sp S.L S.k (n - 1) = ((S.L : ℝ) ^ (n - 1))⁻¹ := by
      change a0 S / ((S.L : ℝ) ^ (n - 1) * a0 S) = _
      field_simp [(a0_pos S).ne']
    have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hCast : Lreal[h] = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
    have hPow : (S.L : ℝ) ^ n = (S.L : ℝ) ^ (n - 1) * (S.L : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hj]
    have hEven : (((S.L : ℝ) ^ 2)⁻¹) ^ n = (((S.L : ℝ) ^ n)⁻¹) ^ 2 := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
    refine (hP _ _ _ hDiag hPla).trans_eq ?_
    rw [hRatio, hCast, hEven, hPow]
    field_simp [hLpos.ne']

theorem determiningBlock_chart_plaquettes (S : SeqDom) (p : BPt S) (hj : 1 ≤ p.val.1)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U₀ : Cfg[S]) {α : ℝ} (hα : 0 ≤ α)
    (hP : ∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) :
    DeterminingBlockPlaquetteChart S p U₀ α := by
  apply determiningBlock_chart_plaquettes_local S p hj hRM U₀ hα Set.univ
    (fun _ _ _ => Set.mem_univ _)
  intro μ ν x hμν hx
  have hScale := p.property.1
  exact hP (p.val.1 - 1) (by omega) μ ν x hμν ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩

def determiningBlockForm (S : SeqDom) (p : BPt S) (A : Forms[S]) : Forms[S] := by
  classical
  exact fun μ x =>
    if S.ef x ∈ S.Δy p.val ∧ S.ef (x + unit _ μ) ∈ S.Δy p.val then A μ x else 0

theorem determiningBlockForm_scaled_le (S : SeqDom) (p : BPt S) (A : Forms[S])
    {t : ℝ} (ht : 0 ≤ t)
    (hNorm : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
      sp S.L S.k p.val.1 * ‖A μ x‖ ≤ t) (μ : Fin 4) (x : Fine[S]) :
    ‖(aC S • determiningBlockForm S p A) μ x‖ ≤ t * (Lreal[hS S] ^ p.val.1)⁻¹ := by
  classical
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hEq : Lreal[hS S] = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  simp only [Pi.smul_apply, determiningBlockForm]
  split_ifs with hx
  · rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le, hEq, ← div_eq_mul_inv]
    refine (le_div_iff₀ (pow_pos hL _)).2 ?_
    rw [show a0 S * ‖A μ x‖ * (S.L : ℝ) ^ p.val.1 =
      sp S.L S.k p.val.1 * ‖A μ x‖ by unfold sp a0; ring]
    exact hNorm μ x hx.1 hx.2
  · simp only [smul_zero, norm_zero]
    positivity

private theorem admissibleTransformation_of_determiningBlockForm (S : SeqDom) (p : BPt S)
    (U₀ : Cfg[S]) (A : Forms[S]) (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    admissibleTransformation S .mean U₀ (moveC U₀ (aC S • determiningBlockForm S p A)) x =
      admissibleTransformation S .mean U₀ (moveC U₀ (aC S • A)) x := by
  classical
  refine admissibleTransformation_congr_on_determining_block S .mean p
    (fun j hj => (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))) ?_ ?_ x hx
  · intro μ y hy hy'
    rfl
  · intro μ y hy hy'
    have hEq : determiningBlockForm S p A μ y = A μ y := ite_eq_left ⟨hy, hy'⟩
    simp only [moveC, Pi.smul_apply, hEq]

private theorem admissibleTransportDomain_congr_on_determining_block (S : SeqDom) (p : BPt S)
    (U₀ W W' : Cfg[S]) (hEq : AgreesOnDeterminingBlock S p 0 W W')
    (j : ℕ) (hj : j < p.val.1) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
    AdmissibleTransportDomain S .mean U₀ W (admissibleTransformation S .mean U₀ W) j y ↔
    AdmissibleTransportDomain S .mean U₀ W' (admissibleTransformation S .mean U₀ W') j y := by
  let z := embedSite[S] j y
  let F := admissibleFactorData S .mean U₀ W j
  let F' := admissibleFactorData S .mean U₀ W' j
  have hSize l (hl : l < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hl.trans_le p.property.1))
  have hz : levelPoint S j z ∈ S.Δy p.val := by
    exact (levelPoint_up S (hj.trans_le p.property.1) y).symm ▸ hy
  have hzFine : S.ef (liftSite[S] j z) ∈ S.Δy p.val := by
    change levelPoint S 0 (liftSite[S] j z) ∈ S.Δy p.val
    rwa [levelPoint_ups S (hj.le.trans p.property.1)]
  have hSameRef : AgreesOnDeterminingBlock S p 0 U₀ U₀ := fun _ _ _ _ => rfl
  have hSameU := admissibleTransformation_congr_on_determining_block S .mean p hSize
    hSameRef hEq _ hzFine
  obtain ⟨hField, hFactor⟩ := admissibleFactorData_congr_on_determining_block S .mean p hSize
    hSameRef hEq j hj.le
  have hAvg := averaged_congr_on_determining_block S p hSize hEq j hj.le
  have hExps (x : Pts (hS S)) :
      expsG (averaged S W j) z (hS S) x = expsG (averaged S W' j) z (hS S) x :=
    expsG_local (hSize j hj) (fun μ q hq hq' => hAvg μ q
      (bm_mem_determining_block S p hj y hy q hq)
      (bm_mem_determining_block S p hj y hy _ hq')) x
  have hExpsF (x : Pts (hS S)) :
      expsG F.1 z (hS S) x = expsG F'.1 z (hS S) x :=
    expsG_local (hSize j hj) (fun μ q hq hq' => hField μ q
      (bm_mem_determining_block S p hj y hy q hq)
      (bm_mem_determining_block S p hj y hy _ hq')) x
  have hSite : F.2 z = F'.2 z := hFactor z hz
  dsimp only [z, F, F'] at hSameU hSite hExps hExpsF
  simp only [AdmissibleTransportDomain, BlockTransportGaugeDomain, Function.comp_apply,
    hSameU, hSite, hExps, hExpsF]

private theorem admissibleSizeStepData_of_local_levels (G : GaugeGroup N) (S : SeqDom)
    (p : BPt S) (U₀ W : Cfg[S]) {α t C₁ C₂ r : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hMean : ∀ {m : ℕ} [NeZero m] {V : Config N m} {y : Site m} {h : ℕ} {x : Pts h},
      IsGField G V → (∀ i, ‖(quotG V y h x i : Mat) - 1‖ ≤ r) →
      trans V y h x ∈ G.carrier)
    (hSmallP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ 1 / 131072)
    (hRealP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ r)
    (hSmallT : 2 ^ 9 * (S.L : ℝ) * (2 * t) ≤ 1 / 4096)
    (hSmallLog : 2 ^ 12 * (S.L : ℝ) * t < Real.log 2)
    (hSmallF : C₂ * t ≤ 1 / 32) (hC₁ : 2 ^ 12 * (S.L : ℝ) ≤ C₁)
    (hLocal : GaugedMoveLocalLevels G S p U₀ W α t)
    (hFactor : GaugedMoveSiteFactors S p U₀ W t C₂) :
    AdmissibleSizeStepData S U₀ W p C₁ t := by
  intro j hj x hx y z w F U P v
  have hy := parent_mem_determining_block S p hj x hx
  have hL : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hjk := hj.trans_le p.property.1
  have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (RetainedInteriorAveragesStep.level_size S hjk)
  obtain ⟨hCov, _, hTrans⟩ := gauged_move_level_transport_estimates G S p U₀ W hα ht
    hSmallP hSmallT hSmallF hLocal hFactor j hj y hy
  have hGeom : transportSize S p t j ≤ 5 * C₁ * t * ((S.L : ℝ) ^ j / (S.L : ℝ) ^ p.val.1) := by
    have hSizeEq : transportSize S p t j =
        (2 ^ 12 * (S.L : ℝ)) * t * ((S.L : ℝ) ^ j / (S.L : ℝ) ^ p.val.1) := by
      unfold transportSize
      rw [pow_succ]
      ring
    rw [hSizeEq]
    have hC : (2 ^ 12 : ℝ) * (S.L : ℝ) ≤ 5 * C₁ := by
      have : 0 ≤ C₁ := le_trans (by positivity) hC₁
      linarith
    gcongr
  have hLogBound : transportSize S p t j < Real.log 2 := by
    refine lt_of_le_of_lt ?_ hSmallLog
    unfold transportSize
    have hq : (S.L : ℝ) ^ (j + 1) / (S.L : ℝ) ^ p.val.1 ≤ 1 :=
      (div_le_one (pow_pos (by linarith : 0 < (S.L : ℝ)) p.val.1)).2
        (pow_le_pow_right₀ hL (Nat.succ_le_of_lt hj))
    calc
      _ ≤ 2 ^ 12 * (1 : ℝ) * t := by gcongr
      _ ≤ 2 ^ 12 * (S.L : ℝ) * t := by gcongr
  have hUn : IsU U := by
    obtain ⟨V, B, hV, hP, hB⟩ := hLocal j hj y hy
    let β := Real.sqrt N * (2 * α)
    have hPl : PlaqBound V (block z (hS S)) β := fun μ ν q _ hq =>
      (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hP _ _ _ hq) (Real.sqrt_nonneg _))
    have hb (q : Level[S,j]) (hq : AxialReference.Bm z (hS S) q) : q ∈ block z (hS S) :=
      ⟨_, hq, (StraightExtension.ofs_rep _ _ _).symm⟩
    have hEq := trans_local hSize
      (fun μ q hq hq' => (hB μ q (hb _ hq) (hb _ hq')).2.1) w
    have hr (i : Fin (nG (hS S) w)) : ‖(quotG V z (hS S) w i : Mat) - 1‖ ≤ r := by
      have hq := RetainedCloseTransports.pair_ratio_bound V V hV.gauge hV.gauge z (hS S) w
        (show 0 ≤ β by positivity) hPl (le_refl (0 : ℝ))
        (fun b _ _ => by simp) (ordG (hS S) w (enumG (hS S) w i)) (ordG (hS S) w (firstG (hS S) w))
        (ordG_perm (hS S) w _) (ordG_perm (hS S) w _)
      exact (by simpa only [quotG, holG, mul_zero, add_zero] using hq :
        ‖(quotG V z (hS S) w i : Mat) - 1‖ ≤ 6 * (hS S : ℝ) ^ 2 * β).trans hRealP
    change IsU (trans (averaged S U₀ j) z (hS S) w)
    rw [← hEq]
    exact G.unitary _ (hMean hV hr)
  obtain ⟨Z, hZ, hZn⟩ := hTrans w
  choose T hT hTn using hTrans
  obtain ⟨Y, hY, hYn⟩ := expMeanLog_of_exponents S _ T hLogBound hT hTn
  exact ⟨hCov, hUn, Y, Z, hY, hZ, hYn.trans hGeom, hZn.trans hGeom⟩

private theorem admissibleTransportDomain_of_local_levels (G : GaugeGroup N) (S : SeqDom)
    (p : BPt S) (U₀ W : Cfg[S]) {α t C₂ : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hSmallP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ 1 / 131072)
    (hSmallT : 2 ^ 9 * (S.L : ℝ) * (2 * t) ≤ 1 / 4096)
    (hSmallF : C₂ * t ≤ 1 / 32)
    (hLocal : GaugedMoveLocalLevels G S p U₀ W α t)
    (hFactor : GaugedMoveSiteFactors S p U₀ W t C₂)
    (hAd : ∀ x : Fine[S], S.ef x ∈ S.Δy p.val → ∀ X : Mat,
      ‖Ad (admissibleTransformation S .mean U₀ W x) X‖ ≤ 2 * ‖X‖)
    (j : ℕ) (hj : j < p.val.1) (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
    AdmissibleTransportDomain S .mean U₀ W (admissibleTransformation S .mean U₀ W) j y := by
  let z := embedSite[S] j y
  let F := admissibleFactorData S .mean U₀ W j
  have hjk := hj.trans_le p.property.1
  have hz : levelPoint S j z ∈ S.Δy p.val := by rwa [levelPoint_up S hjk]
  have hzFine : S.ef (liftSite[S] j z) ∈ S.Δy p.val := by
    change levelPoint S 0 (liftSite[S] j z) ∈ S.Δy p.val
    rwa [levelPoint_ups S hjk.le]
  obtain ⟨Z, hZ, hZn⟩ := hFactor j hj.le z hz
  obtain ⟨hCov, hSlack, _⟩ := gauged_move_level_transport_estimates G S p U₀ W hα ht
    hSmallP hSmallT hSmallF hLocal hFactor j hj y hy
  refine ⟨⟨hAd _ hzFine, fun x i => ?_⟩, hCov⟩
  change ‖expsG (averaged S W j) z (hS S) x i‖ ≤ 1 / 1024
  rw [averaged_eq_gauge_factorData S .mean U₀ W j hjk.le, expsG_gauge]
  change ‖Ad (F.2 z) (expsG F.1 z (hS S) x i)‖ ≤ 1 / 1024
  change F.2 z = expU (Complex.I • Z) at hZ
  rw [hZ]
  refine (norm_adjoint_of_small_exp Z _ (hZn.trans hSmallF)).trans ?_
  have hi := (norm_le_pi_norm _ i).trans (hSlack x)
  linarith
-- Elaborating the relative-average chart transfer uses the dependent site types of the fine lattice.
/-- The quantitative covariance chart and size estimates hold for one
uniform small-field radius. -/
theorem admissible_size_with_covariance [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSmall C₁ : ℝ, 0 < cSmall ∧ 0 ≤ C₁ ∧
      ∀ (S : SeqDom), hS S = h → 11 ≤ S.L →
        2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U₀ : Cfg[S]) (A : Forms[S]) (α : ℝ), 0 ≤ α →
          (S.L : ℝ) ^ 2 * α ≤ cSmall → IsGField G U₀ →
          (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
            hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
          (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall) →
          let W := moveC U₀ (aC S • A)
          AdmissibleTransformationDomain S .mean U₀ W (admissibleTransformation S .mean U₀ W) ∧
          ∀ (p : BPt S), 1 ≤ p.val.1 → ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
            AdmissibleTransformationSizeAt S U₀ A C₁ (admissibleBlockFieldSize S p A) x := by
  obtain ⟨δ, C₂, hδ, hC₂, hChart⟩ := admissibleFactorData_quantitative_chart G hGc h hh
  obtain ⟨r, hr, hMean, -⟩ := G_radius G hGc
  let L := Lreal[h]
  let M : ℝ := 2 ^ 12 * L
  let P : ℝ := 12 * (h : ℝ) ^ 2 * Real.sqrt N
  let T : ℝ := 2 ^ 9 * L * 2
  let C₁ := max M C₂
  let K := P + T + M + C₂ + 1
  let η := min (1 / 1048576 : ℝ) r
  let cSmall := min δ (η / K)
  have hM : 0 ≤ M := by dsimp [M, L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT : 0 ≤ T := by dsimp [T, L]; positivity
  have hK : 0 < K := by dsimp [K]; linarith
  have hη : 0 < η := lt_min (by norm_num) hr
  have hc : 0 < cSmall := lt_min hδ (div_pos hη hK)
  have hBudget {s D : ℝ} (hs : 0 ≤ s) (hs' : s ≤ cSmall) (hD : D ≤ K) : D * s ≤ η := by
    calc
      D * s ≤ K * s := mul_le_mul_of_nonneg_right hD hs
      _ ≤ K * (η / K) := mul_le_mul_of_nonneg_left (hs'.trans (min_le_right _ _)) hK.le
      _ = η := by field_simp
  refine ⟨cSmall, C₁, hc, hM.trans (le_max_left _ _), ?_⟩
  intro S hSh hL hRM U₀ A α hα hαc hU₀ hReg hA W
  have hBlock (p : BPt S) (hj : 1 ≤ p.val.1) :
      (∀ j < p.val.1, ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
          AdmissibleTransportDomain S .mean U₀ W (admissibleTransformation S .mean U₀ W) j y) ∧
      ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
        AdmissibleTransformationSizeAt S U₀ A C₁ (admissibleBlockFieldSize S p A) x := by
    let t := admissibleBlockFieldSize S p A
    obtain ⟨ht, htSmall, hLocalA⟩ := admissibleBlockFieldSize_bounds S p A hc.le hA
    change 0 ≤ t at ht
    change t ≤ cSmall at htSmall
    let A' := determiningBlockForm S p A
    let W' := moveC U₀ (aC S • A')
    let α' := (S.L : ℝ) ^ 2 * α
    have hα' : 0 ≤ α' := by dsimp [α']; positivity
    have hLEq : L = (S.L : ℝ) := by
      dsimp only [L]
      rw [← hSh, ← L_eq S]
    obtain ⟨c, hCentre, hPlaques⟩ := determiningBlock_chart_plaquettes S p hj hRM U₀ hα hReg
    obtain ⟨hChartLevels, hFactors⟩ := hChart S hSh U₀ hU₀ p.val.1 p.property.1 0 c α' t
      (fun j hj => RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
      hα' (hαc.trans (min_le_left _ _)) ht (htSmall.trans (min_le_left _ _))
      hPlaques (aC S • A') fun μ z _ => determiningBlockForm_scaled_le S p A ht hLocalA μ _
    have hFactors' (j : ℕ) (hj : j ≤ p.val.1) (z : Fin 4 → ℤ)
        (hZ : Lat (Lz (hS S)) j z) (hRg : Rg (hS S) p.val.1 0 j z) :
        ∃ Z : Mat, (admissibleFactorData S .mean U₀ W' j).2
          (img (hS S) (baseOf (hS S) S.mT S.k c p.val.1 j) j z) = expU (Complex.I • Z) ∧
          ‖Z‖ ≤ C₂ * t * ((S.L : ℝ) ^ (p.val.1 - j))⁻¹ := by
      have hcast : Lreal[hS S] = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
      simpa only [hcast] using (hFactors j hj z hZ hRg).1
    obtain ⟨hLocal, hAccumulated⟩ := local_move_chart_of_admissible_levels G hGc S p U₀ (aC S • A')
      c hU₀ hα' ht hC₂ hCentre hChartLevels hFactors'
    have hP' : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α')) ≤ η := by
      rw [hSh, show 6 * (h : ℝ) ^ 2 * (Real.sqrt N * (2 * α')) = P * α' by dsimp [P]; ring]
      exact hBudget hα' hαc (by dsimp [K]; linarith)
    have hT' : 2 ^ 9 * (S.L : ℝ) * (2 * t) ≤ η := by
      rw [← hLEq, show 2 ^ 9 * L * (2 * t) = T * t by dsimp [T]; ring]
      exact hBudget ht htSmall (by dsimp [K]; linarith)
    have hM' : 2 ^ 12 * (S.L : ℝ) * t ≤ η := by
      rw [← hLEq]
      exact hBudget ht htSmall (by dsimp [K]; linarith)
    have hF' : C₂ * t ≤ η := hBudget ht htSmall (by dsimp [K]; linarith)
    have hη' : η ≤ 1 / 1048576 := min_le_left _ _
    have hPsmall := hP'.trans (hη'.trans (by norm_num : (1 / 1048576 : ℝ) ≤ 1 / 131072))
    have hTsmall := hT'.trans (hη'.trans (by norm_num : (1 / 1048576 : ℝ) ≤ 1 / 4096))
    have hFsmall := hF'.trans (hη'.trans (by norm_num : (1 / 1048576 : ℝ) ≤ 1 / 32))
    have hSmall : 16 * C₁ * t ≤ 1 := by
      have hC₁ : C₁ ≤ K := max_le (by dsimp [K]; linarith) (by dsimp [K]; linarith)
      linarith [(hBudget ht htSmall hC₁).trans hη']
    have hData := admissibleSizeStepData_of_local_levels G S p U₀ W' (C₁ := C₁) hα' ht hMean hPsmall
      (hP'.trans (min_le_right _ _)) hTsmall (hM'.trans_lt (by linarith [log_two_gt_eighth]))
      hFsmall (by rw [← hLEq]; exact le_max_left _ _) hLocal hAccumulated
    have hNear x hx := admissibleTransformation_near_one_of_step_data S U₀ W' p hL
      (hM.trans (le_max_left _ _)) ht hSmall hData x hx
    have hAgree : AgreesOnDeterminingBlock S p 0 W' W := by
      classical
      intro μ x hx hx'
      have he : determiningBlockForm S p A μ x = A μ x := ite_eq_left ⟨hx, hx'⟩
      change moveC U₀ (aC S • A') μ x = moveC U₀ (aC S • A) μ x
      simp only [A', moveC, Pi.smul_apply, he]
    refine ⟨fun j hj y hy => ?_, fun x hx => ?_⟩
    · apply (admissibleTransportDomain_congr_on_determining_block S p U₀ W' W hAgree j hj y hy).1
      refine admissibleTransportDomain_of_local_levels G S p U₀ W' hα' ht hPsmall hTsmall
        hFsmall hLocal hAccumulated (fun x hx X => ?_) j hj y hy
      exact (admissibleTransformation_size_of_near_one S U₀ A' x hSmall (hNear x hx)).2.2 X |>.1
    · refine admissibleTransformation_size_of_near_one S U₀ A x hSmall ?_
      rw [← admissibleTransformation_of_determiningBlockForm S p U₀ A x hx]
      exact hNear x hx
  exact ⟨fun p j hj => (hBlock p (by omega)).1 j hj, fun p hj => (hBlock p hj).2⟩

/-- The size of the actual admissible transformation, in the units of
each determining block, with the three coefficients of the manuscript. -/
theorem admissible_size [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSmall C₁ : ℝ, 0 < cSmall ∧ 0 ≤ C₁ ∧ AdmissibleSizeEstimate G h cSmall C₁ := by
  obtain ⟨cSmall, C₁, hc, hC₁, h⟩ := admissible_size_with_covariance G hGc h hh
  refine ⟨cSmall, C₁, hc, hC₁, ?_⟩
  intro S hSh hL hRM U₀ A α hα hαc hU₀ hReg _ hA p hj t _ x hx
  exact (h S hSh hL hRM U₀ A α hα hαc hU₀ hReg hA).2 p hj x hx

end

end CoreLean.RetainedGauge
