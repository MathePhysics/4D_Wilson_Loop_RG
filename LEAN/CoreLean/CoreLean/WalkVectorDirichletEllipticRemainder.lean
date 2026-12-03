import CoreLean.WalkVectorDirichletSourceProfile
import CoreLean.WalkVecCurvSite
import CoreLean.WalkVecConstr
import CoreLean.WalkVFacK
import CoreLean.WalkDirichletEllipticInputs
import CoreLean.WalkVectorDirichletElliptic

/-! Terms without source derivatives in the transposed elliptic commutator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SFBounds WalkCommutators SFBox SmallPlaquettes
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- Splitting off the componentwise Laplacian leaves the zero-order
mixed curvature operator, the Hessian curvature, and the constraint. -/
theorem Asop_eq_laplacian_add_curvature (T : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (J : Form1 N (SequenceAverages.N0 T))
    (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
    Asop T hG U J i x =
      Lap a U (J i) x + Kop a U J i x + hessOp' a hG U J i x +
        SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U 1 J i x := by
  dsimp only
  let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
  let f := SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U 1 J i x
  change (Ds2 a U (D1 a U J) i x + hessOp' a hG U J i x) +
      Dfw a U i (Ds1 a U J) x + f =
    Lap a U (J i) x + (Ds2 a U (D1 a U J) i x + Dfw a U i (Ds1 a U J) x - Lap a U (J i) x) +
      hessOp' a hG U J i x + f
  abel

omit [NeZero N] in
/-- In the commutator with the mixed curvature, each transported site
acquires the cutoff difference from that site to the observation site. -/
theorem Kop_cutoff_commutator (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (h : Site (SequenceAverages.N0 T) → ℂ) (J : Form1 N (SequenceAverages.N0 T))
    (a : ℂ) (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    h x • Kop a U J i x - Kop a U (fun j z => h z • J j z) i x =
      Kop a U (fun j z => (h x - h z) • J j z) i x := by
  rw [Kop_eq, Kop_eq, Kop_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comm_eq, comm_eq, comm_eq]
  simp only [Ad_smul]
  module

omit [NeZero N] in
/-- The pointwise mixed curvature contribution with the quantitative
gain from the cutoff slope and from the plaquettes. -/
theorem Kop_cutoff_commutator_bound (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (h : Site (SequenceAverages.N0 T) → ℂ) (J : Form1 N (SequenceAverages.N0 T))
    (a : ℂ) (i : Fin 4) (x : Site (SequenceAverages.N0 T))
    {ω m H : ℝ} (hω : ω ≤ 1 / 48) (hm : 0 ≤ m)
    (hP : ∀ j, j ≠ i → ‖((plaq U j i (x - unit _ j) : GLN) : Mat) - 1‖ ≤ ω)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hLip : ∀ j, j ≠ i → ‖h x - h (x + unit _ i - unit _ j)‖ ≤ 2 * ‖a‖ * m)
    (hJ : ∀ j, j ≠ i → ‖J j (x + unit _ i - unit _ j)‖ ≤ H) :
    ‖h x • Kop a U J i x - Kop a U (fun j z => h z • J j z) i x‖ ≤
      60 * ‖a‖⁻¹ ^ 2 * ω * (2 * ‖a‖ * m * H) := by
  rw [Kop_cutoff_commutator T]
  refine norm_Kop_le a U _ i x hP hω
    (fun j _ Z => (hU j (x - unit _ j) Z).2)
    (fun j _ Z => (hU i (x - unit _ j) Z).1) ?_
  intro j hj
  rw [norm_smul]
  exact mul_le_mul (hLip j hj) (hJ j hj) (norm_nonneg _) (by positivity)

omit [NeZero N] in
/-- The four diagonal second differences are the entire remainder of
the Laplacian commutator after the divergence terms. -/
theorem Lap_cutoff_divergence_add_second (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (a : ℂ) (h : Site (SequenceAverages.N0 T) → ℂ) (v : Form0 N (SequenceAverages.N0 T))
    (x : Site (SequenceAverages.N0 T)) :
    h x • Lap a U v x - Lap a U (mulF h v) x =
      (∑ ν, divPart a (sBw U ν) (sFw U ν) h v x) +
        ∑ ν, WalkCommutators.dfw a ν (WalkCommutators.dbw a ν h) x • v x := by
  have hd (ν : Fin 4) :
      h x • Dbw a U ν (Dfw a U ν v) x - Dbw a U ν (Dfw a U ν (mulF h v)) x =
        divPart a (sBw U ν) (sFw U ν) h v x +
          WalkCommutators.dfw a ν (WalkCommutators.dbw a ν h) x • v x := by
    have hw := congrFun (commDD_div a (sBw U ν) (sFw U ν) h v) x
    change _ = divPart a (sBw U ν) (sFw U ν) h v x +
      WalkCommutators.dfw a ν (WalkCommutators.dbw a ν h) x • v x
    have hk : kappa a (sBw U ν) (sFw U ν) v = 0 := by
      simp only [kappa, Tfw_Tbw, Tbw_Tfw, sub_self, smul_zero]
    have hr : restPart a (sBw U ν) (sFw U ν) h v x =
        WalkCommutators.dfw a ν (WalkCommutators.dbw a ν h) x • v x := by
      simp only [restPart, Tfw_Tbw, hk, Pi.sub_apply, mulF, Pi.zero_apply, smul_zero, sub_zero]
      rfl
    rw [Pi.add_apply, hr] at hw
    exact hw
  simp only [Lap, Finset.smul_sum, ← Finset.sum_sub_distrib, hd, Finset.sum_add_distrib]

set_option maxHeartbeats 1000000 in
-- Normalize the additive expressions without unfolding the elliptic operators.
/-- The remainder of the elliptic commutator after the divergence is
the diagonal cutoff second difference and three order-zero commutators. -/
theorem vector_elliptic_commutator_divergence_remainder (T : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    (h : Site (SequenceAverages.N0 T) → ℝ) (J : Form1 N (SequenceAverages.N0 T))
    (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
    let f (z : Site (SequenceAverages.N0 T)) : ℂ := h z
    let v := HL h J
    let B := SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    (HL h (Asop T hG U J) - Asop T hG U v) i x =
      (∑ ν, divPart a (sBw U ν) (sFw U ν) f (J i) x) +
        ((∑ ν, WalkCommutators.dfw a ν (WalkCommutators.dbw a ν f) x • J i x) +
          (f x • Kop a U J i x - Kop a U v i x) +
          (f x • hessOp' a hG U J i x - hessOp' a hG U v i x) +
          (f x • B J i x - B v i x)) := by
  dsimp only
  let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
  let f (z : Site (SequenceAverages.N0 T)) : ℂ := h z
  change f x • Asop T hG U J i x - Asop T hG U (HL h J) i x = _
  rw [Asop_eq_laplacian_add_curvature T hG U J, Asop_eq_laplacian_add_curvature T hG U (HL h J)]
  simp only [smul_add]
  have he := Lap_cutoff_divergence_add_second T U a f (J i) x
  change f x • Lap a U (J i) x - Lap a U (HL h J i) x = _ at he
  apply sub_eq_zero.mp
  calc
    _ = (f x • Lap a U (J i) x - Lap a U (HL h J i) x) -
        ((∑ ν, divPart a (sBw U ν) (sFw U ν) f (J i) x) +
          ∑ ν, WalkCommutators.dfw a ν (WalkCommutators.dbw a ν f) x • J i x) := by abel
    _ = 0 := sub_eq_zero.mpr he

set_option maxHeartbeats 3000000 in
-- The positive powers of the local block scale cancel in the box sum.
/-- The part of the elliptic commutator without a source derivative,
normalized by the square of the physical spacing at the output block. -/
theorem vector_elliptic_remainder_site (T : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (J : Form1 N (SequenceAverages.N0 T)) (i : Fin 4) (x : Site (SequenceAverages.N0 T))
    (hn : 1 < SequenceAverages.N0 T) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    {m m₂ H ω K : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂) (hH : 0 ≤ H) (hω : 0 ≤ ω) (hω' : ω ≤ 1 / 48)
    (hK : 0 ≤ K) (hJ : ∀ j z, ‖J j z‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let a := SequenceAverages.a0 T
    let u := (T.L : ℝ) ^ T.toDomSeq.sc x
    let f (z : Site (SequenceAverages.N0 T)) : ℂ := h z
    (∀ z w, |h z - h w| ≤ a * m * (Blocks.dinf z w : ℝ)) →
    (∀ ν, ‖WalkCommutators.dfw (a : ℂ) ν (WalkCommutators.dbw (a : ℂ) ν f) x‖ ≤ m₂) →
    (∀ j, j ≠ i → ‖((plaq U j i (x - unit _ j) : GLN) : Mat) - 1‖ ≤ ω * u⁻¹) →
    (∀ μ ν z, μ < ν → Contains μ ν z i x → ‖((plaq U μ ν z : GLN) : Mat) - 1‖ ≤ ω * u⁻¹) →
    (∀ μ ν z, μ < ν → Contains μ ν z i x →
      Blocks.dinf z x ≤ 1 ∧ Blocks.dinf (z + unit _ μ) x ≤ 2 ∧ Blocks.dinf (z + unit _ ν) x ≤ 2) →
    (∀ (B : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U B q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖B b.2 b.1‖) →
    (a * u) ^ 2 * ‖(HL h (Asop T hG U J) - Asop T hG U (HL h J)) i x -
      ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) f (J i) x‖ ≤
      (4 * m₂ * (a * u) ^ 2 + (120 + 504 * ((N : ℝ) * Real.sqrt N)) * ω * (a * u * m) +
        768 * N * K ^ 2 * (T.L : ℝ) * (a * u * m)) * H := by
  classical
  dsimp only
  intro hLip h₂ hPm hPh hgeom hQ
  let a := SequenceAverages.a0 T
  let L := (T.L : ℝ)
  let u := L ^ T.toDomSeq.sc x
  let f (z : Site (SequenceAverages.N0 T)) : ℂ := h z
  let η (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4) := 2 * m * a * L ^ q.1
  let X := (QB T).filter fun q => (x, i) ∈ Bq T q.1 q.2.1 q.2.2
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hL₀ : 0 < L := by dsimp only [L]; exact_mod_cast T.Lpos
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast T.Lpos
  have hu : 0 < u := pow_pos hL₀ _
  have hu₁ : 1 ≤ u := one_le_pow₀ hL₁
  have hωu : ω * u⁻¹ ≤ 1 / 48 := by
    rw [← div_eq_mul_inv]
    exact (div_le_self hω hu₁).trans hω'
  have hclose (z : Site (SequenceAverages.N0 T)) (hz : Blocks.dinf z x ≤ 2) :
      ‖f x - f z‖ ≤ 2 * ‖(a : ℂ)‖ * m := by
    simp only [f, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hd : (Blocks.dinf x z : ℝ) ≤ 2 := by rw [Blocks.dinf_comm]; exact_mod_cast hz
    exact (hLip x z).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))
  have hKop := Kop_cutoff_commutator_bound T U f J (a : ℂ) i x hωu hm hPm hU
    (fun j _ => by
      apply hclose
      have h' := Blocks.dinf_triangle (x + unit _ i - unit _ j) (x + unit _ i) x
      have h₁ : Blocks.dinf (x + unit _ i - unit _ j) (x + unit _ i) ≤ 1 := by
        rw [Blocks.dinf_comm]
        have ht := dinf_add_unit (x + unit _ i - unit _ j) j
        rwa [sub_add_cancel] at ht
      have h₂ := dinf_add_unit x i
      omega) (fun j _ => hJ j _)
  have hHess := curv_site hG (Complex.ofReal_ne_zero.2 ha.ne') hn U f J i x hm
    (hωu.trans (by norm_num)) hPh
    (fun μ ν z _ _ Z => ⟨(hU μ z Z).1, (hU ν z Z).1⟩)
    (fun μ ν z hlt hc => by
      obtain ⟨h₀, hμ, hν⟩ := hgeom μ ν z hlt hc
      exact ⟨hclose z (h₀.trans (by norm_num)), hclose _ hμ, hclose _ hν⟩)
    (fun μ ν z _ _ => ⟨hJ μ z, hJ ν _, hJ μ _, hJ ν z⟩)
  have hη (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4) (_ : q ∈ QB T)
      (_ : (x, i) ∈ Bq T q.1 q.2.1 q.2.2) (b : Site (SequenceAverages.N0 T) × Fin 4)
      (hb : b ∈ Bq T q.1 q.2.1 q.2.2) : |h b.1 - h q.2.1| ≤ η q := by
    have hd : (Blocks.dinf b.1 q.2.1 : ℝ) ≤ 2 * L ^ q.1 := by
      dsimp only [L]
      exact_mod_cast (dinf_Xc T (Finset.mem_filter.mp hb).2.1).1
    exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by dsimp [η]; ring))
  have hcon := comm_constraint_bound T U 1 h J i x hK hH η hQ hη (fun _ _ _ b _ => hJ b.2 b.1)
  have hcard := card_QB_bond T hRM (x, i)
  have hsum : u ^ 2 * (∑ q ∈ X, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ *
      (16 * K ^ 2 * η q * H)) ≤ 768 * K ^ 2 * L * (a * u * m) * H := by
    rw [Finset.mul_sum]
    let c := 32 * K ^ 2 * L * (a * u * m) * H
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    calc
      _ ≤ ∑ _q ∈ X, c := by
        refine Finset.sum_le_sum fun q hq' => ?_
        obtain ⟨hq, hx⟩ := Finset.mem_filter.mp hq'
        have hp : u ≤ L ^ q.1 * L := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hL₁ (hcard.2 q hq hx)
        have hv := pow_pos hL₀ q.1
        calc
          _ = (32 * K ^ 2 * m * a * u * H) * (u / L ^ q.1) := by
            dsimp only [η]
            field_simp [hv.ne'] <;> ring
          _ ≤ (32 * K ^ 2 * m * a * u * H) * L :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hv).2 (hp.trans_eq (mul_comm _ _))) (by positivity)
          _ = c := by dsimp only [c]; ring
      _ = (X.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 24 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.1) hc
      _ = _ := by dsimp only [c]; ring
  have hsec : ‖∑ ν, WalkCommutators.dfw (a : ℂ) ν
      (WalkCommutators.dbw (a : ℂ) ν f) x • J i x‖ ≤ 4 * (m₂ * H) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ν : Fin 4, m₂ * H := by
        refine Finset.sum_le_sum fun ν _ => ?_
        rw [norm_smul]
        exact mul_le_mul (h₂ ν) (hJ i x) (norm_nonneg _) hm₂
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [vector_elliptic_commutator_divergence_remainder T hG U h J i x, add_sub_cancel_left]
  have hbound := add_le_add (add_le_add (add_le_add hsec hKop) hHess) hcon
  have hnorm (A B C D : Mat) : ‖A + B + C + D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ :=
    (norm_add_le (A + B + C) D).trans (add_le_add
      ((norm_add_le (A + B) C).trans (add_le_add (norm_add_le A B) le_rfl)) le_rfl)
  refine (mul_le_mul_of_nonneg_left (hnorm _ _ _ _) (sq_nonneg (a * u))).trans ?_
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg (a * u))).trans ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg ha.le, norm_one, mul_one, mul_add]
  have he : (a * u) ^ 2 * ((N : ℝ) * (a ^ 2)⁻¹ *
      ∑ q ∈ X, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * H)) =
      (N : ℝ) * (u ^ 2 * ∑ q ∈ X, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * H)) := by
    generalize (∑ q ∈ X, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * H)) = V
    field_simp [ha.ne'] <;> ring
  rw [he]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N))).trans_eq ?_
  field_simp [ha.ne', hu.ne'] <;> ring

set_option maxHeartbeats 2400000 in
-- Spacing conversion uses the inverse-square power at the source block.
/-- Apply the clipped Green operator to a source whose bound contains
the inverse square of the local physical spacing. Scale conversion
cancels that square and uses part of the available exponential decay. -/
theorem clipped_vector_scaled_source_blocks (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 7 / 8 * dsf1 T N) (hK : ClippedVectorKernel T U F Bv Bg)
    (s : Finset (Bp T)) (J : Form1 N (SequenceAverages.N0 T)) (M : Bp T → ℝ)
    (hM : ∀ y ∈ s, 0 ≤ M y)
    (hJ : ∀ i x, (SequenceAverages.a0 T * (T.L : ℝ) ^ T.toDomSeq.sc x) ^ 2 * ‖J i x‖ ≤
      M ⟨bc T.toDomSeq x, bc_mem_detB T x⟩)
    (hsupp : ∀ i x, (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s → J i x = 0) :
    let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    ∀ k z, ‖F J k z‖ ≤ (2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * (T.L : ℝ) ^ 2) *
      ∑ y ∈ s, Real.exp (-((ρ - 2 * ε) * T.dF z y.1)) * M y := by
  classical
  dsimp only
  let a := SequenceAverages.a0 T
  let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let scale (x : Site (SequenceAverages.N0 T)) := (T.L : ℝ) ^ T.toDomSeq.sc x
  let bl (x : Site (SequenceAverages.N0 T)) : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  let Jb (y : Bp T) : Form1 N (SequenceAverages.N0 T) := fun i x => if bl x = y then J i x else 0
  let b (y : Bp T) : ℝ := M y / (a * scale y.1) ^ 2
  let K₀ := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  have hp (x) : 0 < scale x := pow_pos hL _
  have hB (y) (hy : y ∈ s) : 0 ≤ b y := div_nonneg (hM y hy) (sq_nonneg _)
  have hsum : ∑ y ∈ s, Jb y = J := by
    funext i x
    simp only [Finset.sum_apply, Jb]
    by_cases hx : bl x ∈ s
    · rw [Finset.sum_eq_single_of_mem (bl x) hx]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
    · rw [hsupp i x hx]
      simp
  intro k z
  rw [← hsum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hJb (i x) : ‖Jb y i x‖ ≤ b y := by
    dsimp only [Jb]
    split_ifs with h
    · have he : scale y.1 = scale x := by
        rw [← h]
        dsimp only [bl, scale]
        rw [sc_bc]
      apply (le_div_iff₀ (pow_pos (mul_pos ha (hp _)) _)).2
      have hx := hJ i x
      change (a * scale x) ^ 2 * ‖J i x‖ ≤ M (bl x) at hx
      rw [h, mul_comm] at hx
      rw [he]
      exact hx
    · rw [norm_zero]
      exact hB y hy
  have hJs (i x) (hx : bc T.toDomSeq x ≠ y.1) : Jb y i x = 0 :=
    ite_eq_right fun h => hx (congrArg Subtype.val h)
  have hv := (clipped_vector_site_profiles T U F hBv hBg hρ hρ' hK y
    (Jb y) (hB y hy) hJb hJs).1 k z
  have hrat : scale z / scale y.1 ≤ (T.L : ℝ) * Real.exp (ε * T.dF z y.1) := by
    have hb := (pow_sc_le_dF T y.1 z).1
    rw [T.dF_comm y.1 z] at hb
    apply (div_le_iff₀ (hp _)).2
    exact hb.trans_eq (by change (T.L : ℝ) * scale y.1 * Real.exp (ε * T.dF z y.1) = _; ring)
  have hbox := pow_le_pow_left₀ (div_nonneg (hp z).le (hp y.1).le) hrat 2
  have hmul : 0 ≤ K₀ * Real.exp (-(ρ * T.dF z y.1)) * M y := by
    have hMy := hM y hy
    dsimp only [K₀]
    positivity
  calc
    _ ≤ ((scale z / scale y.1) ^ 2) * (K₀ * Real.exp (-(ρ * T.dF z y.1)) * M y) := by
      refine hv.trans_eq ?_
      change a ^ 2 * scale z ^ 2 * (2 * Real.sqrt N * Bv * b y * Real.exp (2 * ρ)) *
        Real.exp (-(ρ * T.dF z y.1)) = _
      dsimp only [b, K₀]
      have hj := hp y.1
      field_simp [ha.ne', hj.ne'] <;> ring
    _ ≤ ((T.L : ℝ) * Real.exp (ε * T.dF z y.1)) ^ 2 *
        (K₀ * Real.exp (-(ρ * T.dF z y.1)) * M y) := mul_le_mul_of_nonneg_right hbox hmul
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have he : (2 : ℝ) * (ε * T.dF z y.1) + -(ρ * T.dF z y.1) = -((ρ - 2 * ε) * T.dF z y.1) := by ring
      rw [← he, Real.exp_add]
      simp only [Nat.cast_ofNat]
      change _ = K₀ * (T.L : ℝ) ^ 2 * (Real.exp (2 * (ε * T.dF z y.1)) *
        Real.exp (-(ρ * T.dF z y.1)) * M y)
      ring

set_option maxHeartbeats 3500000 in
-- The cutoff bounds use the original spacing and the vector operator uses the local sequence.
open SeqDom WalkBridge PartitionUnity SmallFieldDecay in
/-- At a retained bond near the cutoff, the normalized order-zero
source of the transposed elliptic term has an inverse-large-block gain.
The curvature inputs use the actual local regular gauge. -/
theorem vector_dirichlet_elliptic_remainder_near
    {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ sM S q.1)
    (hx₀ : S.ef x ∈ ΩD) {D : Set (Site (SequenceAverages.N0 S))}
    (hb₀ : x ∈ D) (hb₁ : x + unit _ i ∈ D)
    {H K α C₁ C₂ : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hJ : ∀ j z, ‖J j z‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (B : Form1 N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → GLN)
    (hg : ∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let a := SequenceAverages.a0 T
    let u := (T.L : ℝ) ^ T.toDomSeq.sc x
    let h := hWDir S hM hR hD q
    let k₁ := 776 * max C₁ 3 * S.L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    (2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    WideDom T D → RegFieldOn T D B α →
    (∀ μ z, z ∈ nearD T D → U μ z = (cfgX B).gauge g μ z) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    (a * u) ^ 2 * ‖(HL h (Asop S hG U J) - Asop S hG U (HL h J)) i x -
      ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) (fun z => (h z : ℂ)) (J i) x‖ ≤
      ((4 * k₂ * (S.L : ℝ) ^ 2 +
        ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * S.L) + 768 * N * K ^ 2 * S.L) *
          k₁ * S.L) / (S.L : ℝ) ^ S.mM) * H := by
  classical
  dsimp only
  intro hRMT hw hB hagree hQ
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let a := SequenceAverages.a0 T
  let L := (S.L : ℝ)
  let u := L ^ T.toDomSeq.sc x
  let h := hWDir S hM hR hD q
  let s := sM S q.1
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let m := k₁ / s
  let m₂ := k₂ / s ^ 2
  let ω := 10 * α * L
  have hL₀ : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hs : 0 < s := sM_pos (S := S) q.1
  have hk₁ : 0 ≤ k₁ := by
    have h₃ : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [k₁]
    positivity
  have hk₂ : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  have hm : 0 ≤ m := div_nonneg hk₁ hs.le
  have hm₂ : 0 ≤ m₂ := div_nonneg hk₂ (sq_nonneg _)
  have hd (z w : Site (SequenceAverages.N0 T)) : |h z - h w| ≤ a * m * (Blocks.dinf z w : ℝ) := by
    refine (hWDir_lip S hM hR hD h1 hC₁ q z w).trans_eq ?_
    change k₁ / s * ((Blocks.dinf z w : ℝ) * a) = _
    dsimp only [m]
    ring
  have hsecond (ν : Fin 4) :
      ‖WalkCommutators.dfw (a : ℂ) ν (WalkCommutators.dbw (a : ℂ) ν (fun z => (h z : ℂ))) x‖ ≤ m₂ := by
    have hb := dir_cutoff_signed_second hM hR hD h1 hC₁ h2 hC₂ q x hx₀ true ν false ν
    have hb' : |h (x + unit _ ν - unit _ ν) - h (x + unit _ ν) - h (x - unit _ ν) + h x| ≤
        m₂ * a ^ 2 := by
      simp only [sh, ite_true, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at hb
      have hbs : |h (x + unit _ ν - unit _ ν) - h (x + unit _ ν) - h (x - unit _ ν) + h x| ≤
          k₂ * a ^ 2 / s ^ 2 := hb
      refine hbs.trans_eq ?_
      dsimp only [m₂]
      ring
    have he : WalkCommutators.dfw (a : ℂ) ν (WalkCommutators.dbw (a : ℂ) ν (fun z => (h z : ℂ))) x =
        ((a : ℂ) ^ 2)⁻¹ * ((h (x + unit _ ν - unit _ ν) - h (x + unit _ ν) -
          h (x - unit _ ν) + h x : ℝ) : ℂ) := by
      simp only [WalkCommutators.dfw, WalkCommutators.dbw, WalkCommutators.dF, Complex.ofReal_sub,
        Complex.ofReal_add, mul_sub, ← inv_pow]
      ring
    rw [he, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by field_simp [ha.ne'])
  have hP (μ ν y) (hy : Contains μ ν y i x) :
      ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤ ω * u⁻¹ :=
    dirichlet_plaquette_curvature_bound T G hRMT hw hB hα hα' U g hg hagree hb₀ hb₁ hy
  have hPm (j : Fin 4) (_ : j ≠ i) : ‖((plaq U j i (x - unit _ j) : GLN) : Mat) - 1‖ ≤ ω * u⁻¹ :=
    hP _ _ _ (Or.inr ⟨rfl, Or.inl (sub_add_cancel _ _)⟩)
  have hgeom (μ ν y) (_ : μ < ν) (hy : Contains μ ν y i x) :
      Blocks.dinf y x ≤ 1 ∧ Blocks.dinf (y + unit _ μ) x ≤ 2 ∧ Blocks.dinf (y + unit _ ν) x ≤ 2 := by
    have h₀ : Blocks.dinf y x ≤ 1 := by
      rcases hy with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
      · rw [dinf_self'' S]; omega
      · rw [Blocks.dinf_comm]; exact dinf_add_unit _ _
      · rw [Blocks.dinf_comm]; exact dinf_add_unit _ _
      · rw [dinf_self'' S]; omega
    exact ⟨h₀, (dinf_add_unit_le S y x μ).trans (by omega), (dinf_add_unit_le S y x ν).trans (by omega)⟩
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := by exact_mod_cast hRMT
  rw [K_near_eq_for_cutoff hM hR hqt hme heM hG hM2 hRMS hRMT hn U h J i hx]
  have hb := vector_elliptic_remainder_site T hG U h J i x hFine hRM hm hm₂ hH
    (by dsimp only [ω]; positivity : 0 ≤ ω) hω hK hJ hU hd hsecond hPm
    (fun μ ν y _ => hP μ ν y) hgeom hQ
  have hsc : T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
    rw [sc_near_eq hM hR hqt hme heM (hx.trans (by linarith))]
    exact sc_le_of_near hM hR hqt (hx.trans (by linarith))
  have hr : 0 < L ^ (q.1 : ℕ) := pow_pos hL₀ _
  have hM₀ : 0 < L ^ S.mM := pow_pos hL₀ _
  have hM₁ : 1 ≤ L ^ S.mM := one_le_pow₀ hL₁
  have hsEq : s = L ^ S.mM * L ^ (q.1 : ℕ) * a := by
    change sM S q.1 = _ * _ * eta S.L S.k
    simp only [sM, sp, Nat.cast_pow]
    ring
  have hratio : a * u / s ≤ L / L ^ S.mM := by
    have hp : u ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL₁ hsc
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha.le) hs.le).trans_eq ?_
    rw [pow_succ, hsEq]
    field_simp [ha.ne', hr.ne', hM₀.ne'] <;> ring
  have hfirst : a * u * m ≤ k₁ * L / L ^ S.mM := by
    calc
      _ = k₁ * (a * u / s) := by dsimp only [m]; ring
      _ ≤ k₁ * (L / L ^ S.mM) := mul_le_mul_of_nonneg_left hratio hk₁
      _ = _ := by ring
  have hsq : m₂ * (a * u) ^ 2 ≤ k₂ * L ^ 2 / L ^ S.mM := by
    have hp := pow_le_pow_left₀ (by dsimp only [u]; positivity : 0 ≤ a * u / s) hratio 2
    calc
      _ = k₂ * (a * u / s) ^ 2 := by dsimp only [m₂]; ring
      _ ≤ k₂ * (L / L ^ S.mM) ^ 2 := mul_le_mul_of_nonneg_left hp hk₂
      _ = (k₂ * L ^ 2 / L ^ S.mM) / L ^ S.mM := by ring
      _ ≤ _ := div_le_self (by positivity) hM₁
  refine hb.trans ?_
  have h₀ : 4 * m₂ * (a * u) ^ 2 ≤ 4 * (k₂ * L ^ 2 / L ^ S.mM) := by nlinarith only [hsq]
  have h₁ := mul_le_mul_of_nonneg_left hfirst
    (by dsimp only [ω]; positivity : 0 ≤ (120 + 504 * ((N : ℝ) * Real.sqrt N)) * ω)
  have h₂ := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 768 * (N : ℝ) * K ^ 2 * L)
  refine (mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₀ h₁) h₂) hH).trans_eq ?_
  change _ = ((4 * k₂ * L ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * ω + 768 * N * K ^ 2 * L) * k₁ * L) / L ^ S.mM) * H
  ring

/-- A single-block source gives zero for the local order-zero remainder
when that block is beyond the operator stencil. -/
theorem vector_elliptic_remainder_zero_far_source (T : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (U : Config N (SequenceAverages.N0 T))
    (h : Site (SequenceAverages.N0 T) → ℝ) (J : Form1 N (SequenceAverages.N0 T))
    (i : Fin 4) (x : Site (SequenceAverages.N0 T))
    (hn : ∀ l, 4 * SequenceAverages.hS T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS T) T.mT T.k l)
    (hRM : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (p : Bp T) (hJ : ∀ j z, bc T.toDomSeq z ≠ p.1 → J j z = 0)
    (hx : 16 * (T.L : ℝ) + 2 < T.dF x p.1) :
    let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
    (HL h (Asop T hG U J) - Asop T hG U (HL h J)) i x -
      ∑ ν, divPart a (sBw U ν) (sFw U ν) (fun z => (h z : ℂ)) (J i) x = 0 := by
  dsimp only
  let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
  let f (z : Site (SequenceAverages.N0 T)) : ℂ := h z
  have hzero (j : Fin 4) (z : Site (SequenceAverages.N0 T))
      (hz : Blocks.dinf z x ≤ 2 ∨
        ∃ q ∈ QB T, (x, i) ∈ Bq T q.1 q.2.1 q.2.2 ∧ z ∈ Xc T q.1 q.2.1 q.2.2) : J j z = 0 := by
    refine hJ j z fun he => ?_
    have hd := (elliptic_stencil_scale_distance T hRM x z i hz).2
    have hb := SFBounds.dF_bc_le (S := T) z
    rw [he] at hb
    have ht := T.dF_triangle x z p.1
    linarith
  have hAs := Asop_zero_near T hG hn U J x i (fun j z hz => hzero j z (Or.inl hz))
    (fun q hq hx b hb => hzero b.2 b.1
      (Or.inr ⟨q, hq, hx, (Finset.mem_filter.mp hb).2.1⟩))
  have hHs := Asop_zero_near T hG hn U (HL h J) x i
    (fun j z hz => by change (h z : ℂ) • J j z = 0; rw [hzero j z (Or.inl hz), smul_zero])
    (fun q hq hx b hb => by
      change (h b.1 : ℂ) • J b.2 b.1 = 0
      rw [hzero b.2 b.1 (Or.inr ⟨q, hq, hx, (Finset.mem_filter.mp hb).2.1⟩), smul_zero])
  have hdiv : ∑ ν, divPart a (sBw U ν) (sFw U ν) f (J i) x = 0 := by
    refine Finset.sum_eq_zero fun ν _ => ?_
    have h₀ : J i x = 0 := hzero i x (Or.inl (by rw [dinf_self'' T]; omega))
    have hp : J i (x + unit _ ν) = 0 :=
      hzero i _ (Or.inl ((dinf_add_unit x ν).trans (by norm_num)))
    have hm : J i (x - unit _ ν) = 0 :=
      hzero i _ (Or.inl ((dinf_sub_unit_le T x x ν).trans (by rw [dinf_self'' T]; norm_num)))
    rw [congrFun (vector_laplacian_divpart_as_backward T U a ν f (J i)) x]
    simp [Dbw, h₀, hp, hm, sub_add_cancel, Ad]
  change (h x : ℂ) • Asop T hG U J i x - Asop T hG U (HL h J) i x -
    ∑ ν, divPart a (sBw U ν) (sFw U ν) f (J i) x = 0
  rw [hAs, hHs, hdiv]
  simp

end WalkLocal
end CoreLean
