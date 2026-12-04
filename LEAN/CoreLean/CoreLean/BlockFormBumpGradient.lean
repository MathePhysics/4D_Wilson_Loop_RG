import CoreLean.BlockFormLayerBump
import CoreLean.BlockFormBumpStrip
import CoreLean.TestFieldStrip

/-! The strip of a multiscale bump is made from actual fine-lattice
plaquettes of the previous layer. This identifies neighbouring coordinate
paths without passing through a cut of the cyclic coordinate. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex LatticePaths BlockHolonomies SFBounds

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private lemma center_dist_initial (c : LBond S) :
    dist c.1.2.1 (center S c) ≤ c.ac := by
  classical
  unfold center
  split_ifs
  · simpa using (LBond.ac_pos c).le
  · exact S.dist_bend c.scale c.1.2.1 c.1.2.2

lemma fineSize_ge {j : ℕ} (hj : j ≤ S.k) : 6 * S.L ^ j ≤ SequenceAverages.N0 S := by
  have hK : 6 ≤ Kj S j := by
    have h : S.L ≤ S.L ^ (S.mT + S.k - j) := by
      simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos
        (show 1 ≤ S.mT + S.k - j from by have := S.one_le_mT; omega)
    unfold Kj
    have := S.three_le_L
    omega
  rw [← L_pow_mul_K (S := S) hj, Nat.mul_comm 6]
  exact Nat.mul_le_mul_left _ hK

/-- At a site used by a nonzero positive-scale bump, every displacement from
that site to the initial endpoint has magnitude at most (3L^j/2). -/
theorem displacement_bound (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) (κ : Fin 4) :
    2 * (displacement S c x κ).natAbs ≤ 3 * S.L ^ c.scale := by
  let y := crd S 0 c.1.2.1
  have hy : S.ef y = c.1.2.1 := ef_crd0 S (T_zero_of_mem S c.property.2.1)
  have hxcell := (coefficient_support_pos S c hj hx).2.1
  have hxcenter : dist (S.ef x) (center S c) ≤ c.ac / 2 :=
    S.mem_Δ_dist hxcell
  have hdist : dist (S.ef y) (S.ef x) ≤ 3 / 2 * c.ac := by
    rw [hy]
    refine (dist_triangle _ (center S c) _).trans ?_
    rw [dist_comm (center S c) (S.ef x)]
    linarith [center_dist_initial S c]
  rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)] at hdist
  change (Blocks.dinf y x : ℝ) * SequenceAverages.a0 S ≤ 3 / 2 * c.ac at hdist
  have ha := SequenceAverages.a0_pos S
  have hd : (Blocks.dinf y x : ℝ) ≤ 3 / 2 * (S.L : ℝ) ^ c.scale := by
    apply (mul_le_mul_iff_of_pos_right ha).mp
    have he : c.ac = (S.L : ℝ) ^ c.scale * SequenceAverages.a0 S := rfl
    rw [he] at hdist
    nlinarith only [hdist]
  have hc : ((displacement S c x κ).natAbs : ℝ) ≤ (Blocks.dinf y x : ℝ) :=
    by exact_mod_cast Blocks.cd_le_dinf y x κ
  exact_mod_cast (show 2 * ((displacement S c x κ).natAbs : ℝ) ≤
    3 * (S.L : ℝ) ^ c.scale by linarith)

theorem displacement_add_unit (c : LBond S) (x : Fine) (κ : Fin 4)
    (h : 2 * (displacement S c x κ).natAbs ≤ 3 * S.L ^ c.scale) :
    displacement S c (x + unit _ κ) = displacement S c x - Pi.single κ 1 := by
  funext i
  by_cases hi : i = κ
  · subst i
    let m := displacement S c x κ
    have hn := fineSize_ge S (j := c.scale) c.property.1
    have hL : 0 < S.L ^ c.scale := pow_pos S.Lpos _
    have hn' : (6 : ℤ) * ((S.L ^ c.scale : ℕ) : ℤ) ≤ (SequenceAverages.N0 S : ℤ) :=
      by exact_mod_cast hn
    have hL' : (0 : ℤ) < ((S.L ^ c.scale : ℕ) : ℤ) := by exact_mod_cast hL
    have hm : (2 : ℤ) * (m.natAbs : ℤ) ≤ 3 * ((S.L ^ c.scale : ℕ) : ℤ) :=
      by exact_mod_cast h
    have hcut₁ : -(SequenceAverages.N0 S : ℤ) < 2 * (m - 1) := by omega
    have hcut₂ : 2 * (m - 1) ≤ (SequenceAverages.N0 S : ℤ) := by omega
    have hcast : crd S 0 c.1.2.1 κ - (x κ + 1) =
        ((m - 1 : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      rw [Int.cast_sub, Int.cast_one]
      change _ = ((crd S 0 c.1.2.1 κ - x κ).valMinAbs : ZMod (SequenceAverages.N0 S)) - 1
      rw [ZMod.coe_valMinAbs]
      abel
    simp only [displacement, Pi.add_apply, unit, Pi.single_eq_same, Pi.sub_apply]
    rw [hcast, Blocks.valMinAbs_intCast hcut₁ hcut₂]
    rfl
  · simp [displacement, unit, Pi.single_eq_of_ne hi]

lemma dist_ofs_le (y : Fine) {w : Fin 4 → ℤ} {j : ℕ}
    (hw : ∀ i, (w i).natAbs ≤ 2 * S.L ^ j) :
    dist (S.ef (ofs y w)) (S.ef y) ≤ 2 * sp S.L S.k j := by
  rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
  have hd : Blocks.dinf (ofs y w) y ≤ 2 * S.L ^ j := by
    unfold Blocks.dinf
    apply Finset.sup_le
    intro i _
    have h : (ofs y w) i - y i = (w i : ZMod (SequenceAverages.N0 S)) := by
      simp [ofs]
    rw [h]
    exact (Blocks.cd_intCast_le _).trans (hw i)
  have hh : (Blocks.dinf (ofs y w) y : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by exact_mod_cast hd
  rw [sp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (eta_pos S.Lpos).le

private lemma displacement_end (c : LBond S) (x : Fine) :
    ofs x (displacement S c x) = crd S 0 c.1.2.1 := by
  funext i
  simp only [ofs, Pi.add_apply, displacement, ZMod.coe_valMinAbs]
  abel

private lemma partial_offsets (m w : Fin 4 → ℤ) (P : List (Fin 4))
    (hw : Partial 0 m P w) (i : Fin 4) :
    (w i - m i).natAbs ≤ (m i).natAbs := by
  by_cases hi : i ∈ P
  · have hb := (hw i).2 hi
    simp only [Pi.zero_apply, sub_zero, LatticePaths.Btw] at hb
    rcases le_total 0 (m i) with hm | hm
    · rw [min_eq_left hm, max_eq_right hm] at hb
      omega
    · rw [min_eq_right hm, max_eq_left hm] at hb
      omega
  · rw [(hw i).1 hi]
    simp

private lemma previousLayer_ladder (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) (κ : Fin 4) (P : List (Fin 4)) (hP : P.Nodup) :
    LadderIn ((S.toDomSeq).Ω (c.scale - 1)) (unit _ κ)
      (stair x (displacement S c x) P 0) := by
  let m := displacement S c x
  let y := crd S 0 c.1.2.1
  have hn : 3 ≤ S.L ^ c.scale := S.three_le_L.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos (Nat.one_le_iff_ne_zero.mpr hj))
  have hy : S.ef y = c.1.2.1 := ef_crd0 S (T_zero_of_mem S c.property.2.1)
  have hmove {z : Fine} (hz : dist (S.ef z) (S.ef y) ≤ 2 * c.ac) :
      z ∈ (S.toDomSeq).Ω (c.scale - 1) := by
    apply (S.mem_toDomSeq_Ω).mpr
    apply S.layer_bonds_i_four hRM (j := c.scale) c.property.1 (center_mem_layer S c)
    change dist (S.ef z) (center S c) ≤ 3 * c.ac
    have hb := center_dist_initial S c
    rw [← hy] at hb
    exact (dist_triangle _ (S.ef y) _).trans (by linarith)
  have hpts (w : Fin 4 → ℤ) (hw : Partial 0 m P w) :
      ofs x w ∈ (S.toDomSeq).Ω (c.scale - 1) ∧
        ofs x w + unit _ κ ∈ (S.toDomSeq).Ω (c.scale - 1) := by
    have hm i : (w i - m i).natAbs ≤ (m i).natAbs := partial_offsets m w P hw i
    have hbase : ofs x w = ofs y (w - m) := by
      have hyend : ofs x m = y := displacement_end S c x
      rw [← hyend, ofs_ofs]
      congr 1
      change w = m + (w - m)
      abel
    have h₀ i : ((w - m) i).natAbs ≤ 2 * S.L ^ c.scale := by
      have hh := displacement_bound S c hj hx i
      change 2 * (m i).natAbs ≤ 3 * S.L ^ c.scale at hh
      have hwi := hm i
      simp only [Pi.sub_apply]
      omega
    have h₁ i : (((w - m) + (Pi.single κ 1 : Fin 4 → ℤ)) i).natAbs ≤ 2 * S.L ^ c.scale := by
      simp only [Pi.add_apply, Pi.sub_apply]
      have hh := displacement_bound S c hj hx i
      change 2 * (m i).natAbs ≤ 3 * S.L ^ c.scale at hh
      have hwi := hm i
      have hone : ((Pi.single κ 1 : Fin 4 → ℤ) i).natAbs ≤ 1 := by
        by_cases hi : i = κ <;> simp [hi]
      have ht := Int.natAbs_add_le (w i - m i) ((Pi.single κ 1 : Fin 4 → ℤ) i)
      omega
    refine ⟨hmove ?_, hmove ?_⟩
    · rw [hbase]
      exact dist_ofs_le S y h₀
    · rw [hbase, ← one_smul ℤ (unit (SequenceAverages.N0 S) κ), ← ofs_add_single]
      exact dist_ofs_le S y h₁
  intro t ht
  obtain ⟨w, w', hw, hw', hsite, hplus⟩ := mem_stair x m P 0 hP t ht
  obtain ⟨h₀, h₁⟩ := hpts w hw
  obtain ⟨h₂, h₃⟩ := hpts w' hw'
  rw [hsite, hplus]
  exact ⟨h₀, h₂, h₁, h₃⟩

def beforeDirection (κ : Fin 4) : List (Fin 4) :=
  ([3, 2, 1, 0] : List (Fin 4)).take (3 - κ.val)
private def afterDirection (κ : Fin 4) : List (Fin 4) :=
  ([3, 2, 1, 0] : List (Fin 4)).drop (4 - κ.val)

/-- Neighbouring bump transports sweep at most `9L^j` plaquettes of any
region containing the ladder between their prefixes. -/
theorem transport_strip_hs_of_ladder
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) (κ : Fin 4) {α : ℝ} (hα : 0 ≤ α)
    {D : Set Fine} (hP : PlaqBoundHS U D α)
    (hL : LadderIn D (unit _ κ) (stair x (displacement S c x) (beforeDirection κ) 0)) :
    hs (((U κ x * U.hol (transportPath S c (x + unit _ κ)) *
      (U.hol (transportPath S c x))⁻¹ : GLN) : Mat) - 1) ≤
        9 * (S.L : ℝ) ^ c.scale * α := by
  have horder : beforeDirection κ ++ κ :: afterDirection κ = [3, 2, 1, 0] := by fin_cases κ <;> rfl
  have hpre : κ ∉ beforeDirection κ := by fin_cases κ <;> decide
  have htail : κ ∉ afterDirection κ := by fin_cases κ <;> decide
  have hstrip := forward_strip U hU x (displacement S c x)
    (beforeDirection κ) (afterDirection κ) κ hpre htail hP hL
  dsimp only at hstrip
  rw [horder, ← displacement_add_unit S c x κ (displacement_bound S c hj hx κ)] at hstrip
  refine hstrip.trans (mul_le_mul_of_nonneg_right ?_ hα)
  rw [length_stair]
  have hlen : (beforeDirection κ).length ≤ 4 := by fin_cases κ <;> decide
  have hbound (j : Fin 4) : (displacement S c x j).natAbs ≤ 2 * S.L ^ c.scale := by
    have h := displacement_bound S c hj hx j
    omega
  have hs := List.sum_le_length_nsmul
    ((beforeDirection κ).map fun j => (displacement S c x j).natAbs)
    (2 * S.L ^ c.scale) (fun t ht => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact hbound j)
  have hs' : ((beforeDirection κ).map fun j => (displacement S c x j).natAbs).sum ≤
      (beforeDirection κ).length * (2 * S.L ^ c.scale) := by
    simpa [nsmul_eq_mul] using hs
  have hmul : (beforeDirection κ).length * (2 * S.L ^ c.scale) ≤ 4 * (2 * S.L ^ c.scale) :=
    Nat.mul_le_mul_right _ hlen
  have hf : ((beforeDirection κ).map fun j => (displacement S c x j).natAbs).sum ≤
      9 * S.L ^ c.scale := hs'.trans (hmul.trans (by omega))
  exact_mod_cast hf

/-- The strip of the actual neighbouring bump paths lies in the previous
layer and uses at most `9L^j` fine plaquettes. -/
theorem transport_strip_hs (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) (κ : Fin 4) {α : ℝ} (hα : 0 ≤ α)
    (hP : PlaqBoundHS U ((S.toDomSeq).Ω (c.scale - 1)) α) :
    hs (((U κ x * U.hol (transportPath S c (x + unit _ κ)) *
      (U.hol (transportPath S c x))⁻¹ : GLN) : Mat) - 1) ≤
        9 * (S.L : ℝ) ^ c.scale * α :=
  transport_strip_hs_of_ladder S U hU c hj hx κ hα hP
    (previousLayer_ladder S hRM c hj hx κ (beforeDirection κ) (by fin_cases κ <;> decide))

/-- The scale-dependent plaquette hypothesis gives the stated strip bound for
the transports of the multiscale bump. -/
theorem transport_strip_small_of_ladder
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    {εp : ℝ} (hε : 0 ≤ εp)
    (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) (κ : Fin 4)
    {D : Set Fine} (hP : PlaqBoundHS U D
      (εp * (SequenceAverages.a0 S / sp S.L S.k (c.scale - 1)) ^ 2))
    (hL : LadderIn D (unit _ κ) (stair x (displacement S c x) (beforeDirection κ) 0)) :
    hs (((U κ x * U.hol (transportPath S c (x + unit _ κ)) *
      (U.hol (transportPath S c x))⁻¹ : GLN) : Mat) - 1) ≤
        9 * (S.L : ℝ) ^ 2 * εp * (SequenceAverages.a0 S / c.ac) := by
  let a := SequenceAverages.a0 S
  let ap := sp S.L S.k (c.scale - 1)
  let α := (S.L : ℝ) ^ 2 * εp * (a / c.ac) ^ 2
  have hstep : c.ac = (S.L : ℝ) * ap := by
    change sp S.L S.k c.scale = S.L * sp S.L S.k (c.scale - 1)
    rw [← SeqDom.sp_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)]
  have hlocal : PlaqBoundHS U D α := by
    have he : εp * (a / ap) ^ 2 = α := by
      dsimp only [α]
      rw [hstep]
      have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
      have hap : ap ≠ 0 := (sp_pos S.Lpos _).ne'
      field_simp
    exact he ▸ hP
  have h := transport_strip_hs_of_ladder S U hU c hj hx κ (by dsimp [α]; positivity) hlocal hL
  refine h.trans (le_of_eq ?_)
  have hac : c.ac = (S.L : ℝ) ^ c.scale * a := rfl
  dsimp only [α]
  rw [hac]
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have ha : a ≠ 0 := (SequenceAverages.a0_pos S).ne'
  field_simp
  ring

/-- Scale-dependent plaquette bound for a strip in the previous layer. -/
theorem transport_strip_small (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    {εp : ℝ} (hε : 0 ≤ εp)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
      (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2))
    (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) (κ : Fin 4) :
    hs (((U κ x * U.hol (transportPath S c (x + unit _ κ)) *
      (U.hol (transportPath S c x))⁻¹ : GLN) : Mat) - 1) ≤
        9 * (S.L : ℝ) ^ 2 * εp * (SequenceAverages.a0 S / c.ac) :=
  transport_strip_small_of_ladder S U hU hε c hj hx κ
    (hP _ ((Nat.sub_le _ _).trans c.property.1))
    (previousLayer_ladder S hRM c hj hx κ (beforeDirection κ) (by fin_cases κ <;> decide))

open scoped Matrix.Norms.L2Operator in
private theorem hs_adjoint_difference (W : GLN) (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (Z : Mat) : hs (Ad W Z - Z) ≤ 2 * Real.sqrt N * hs ((W : Mat) - 1) * hs Z := by
  have hWi : ((W⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    LatticePaths.IsU.inv hW
  have hz : hs (Z * ((W⁻¹ : GLN) : Mat)) = hs Z := by
    have h := hs_unitary_mul 1 ((W⁻¹ : GLN) : Mat) Z (one_mem _) hWi
    simpa only [Matrix.one_mul] using h
  have he : Ad W Z - Z =
      ((W : Mat) - 1) * (Z * ((W⁻¹ : GLN) : Mat)) + Z * (((W⁻¹ : GLN) : Mat) - 1) := by
    unfold Ad
    noncomm_ring
  rw [he]
  have h₀ := hs_mul_le_opNorm_mul_hs ((W : Mat) - 1) (Z * ((W⁻¹ : GLN) : Mat))
  have h₁ := hs_mul_le_hs_mul_opNorm Z (((W⁻¹ : GLN) : Mat) - 1)
  rw [hz] at h₀
  have hW₀ := opNorm_le_sqrt_mul_hs ((W : Mat) - 1)
  have hW₁ := opNorm_le_sqrt_mul_hs (((W⁻¹ : GLN) : Mat) - 1)
  rw [hs_inv_sub_one hW] at hW₁
  have hZ := hs_nonneg Z
  exact (hs_add_le _ _).trans
    ((add_le_add (h₀.trans (mul_le_mul_of_nonneg_right hW₀ hZ))
      (h₁.trans (mul_le_mul_of_nonneg_left hW₁ hZ))).trans (le_of_eq (by ring)))

/-! ### The differentiated summand -/

open scoped Matrix.Norms.L2Operator

/-- The derivative of one transported bump, before summing over layer bonds. -/
noncomputable def gradientTerm (U : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (i κ : Fin 4) (x : Fine) (Z : Mat) : Mat :=
  Dfw (SequenceAverages.a0 S : ℂ) U κ
    (fun z => (coefficient S c i z : ℂ) • Ad (U.hol (transportPath S c z)) Z) x

private lemma unit_ne_same (x : Fine) (κ : Fin 4) : x + unit _ κ ≠ x := by
  have h := fineSize_ge S (j := 0) (Nat.zero_le S.k)
  have : Fact (1 < SequenceAverages.N0 S) := ⟨by simpa using (show 1 < SequenceAverages.N0 S by
    rw [pow_zero, mul_one] at h
    omega)⟩
  intro he
  have hh := congrFun he κ
  simp only [Pi.add_apply, unit, Pi.single_eq_same] at hh
  have hz : (1 : ZMod (SequenceAverages.N0 S)) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
  exact one_ne_zero hz

/-- The differentiated bump only needs a strip bound when both coefficients
are nonzero. -/
theorem gradientTerm_bound_of_strip [NeZero N] {G : GaugeGroup N}
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 18 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1)
    (c : LBond S) (i κ : Fin 4) (x : Fine) (Z : Mat)
    (hstrip : c.scale ≠ 0 → coefficient S c i x ≠ 0 →
      coefficient S c i (x + unit _ κ) ≠ 0 →
      hs (((U κ x * U.hol (transportPath S c (x + unit _ κ)) *
        (U.hol (transportPath S c x))⁻¹ : GLN) : Mat) - 1) ≤
          9 * (S.L : ℝ) ^ 2 * εp * (SequenceAverages.a0 S / c.ac)) :
    hs (gradientTerm S U c i κ x Z) ≤ 2 * 1280 * c.ac⁻¹ * hs Z := by
  let a := SequenceAverages.a0 S
  let b := coefficient S c i x
  let b' := coefficient S c i (x + unit _ κ)
  let A := U κ x * U.hol (transportPath S c (x + unit _ κ))
  let B := U.hol (transportPath S c x)
  let X := Ad A Z
  let Y := Ad B Z
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hb : |b' - b| ≤ 1280 * a / c.ac := by
    have h := coefficient_diff S c i κ x
    refine h.trans_eq ?_
    have hc : c.ac = (S.L : ℝ) ^ c.scale * a := rfl
    rw [hc]
    have ha' := ha.ne'
    have hl : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    field_simp
  have hb₀ : |b| ≤ 1280 := (coefficient_le S c i x).trans (by norm_num)
  have hAg : A ∈ G.carrier := G.carrier.mul_mem (hU κ x) (hU.hol_mem _)
  have hBg : B ∈ G.carrier := hU.hol_mem _
  have hX : hs X = hs Z := hs_Ad_unitary (G.unitary _ hAg) _
  have hY : hs Y = hs Z := hs_Ad_unitary (G.unitary _ hBg) _
  have hterm : gradientTerm S U c i κ x Z =
      (a : ℂ)⁻¹ • ((b' : ℂ) • X - (b : ℂ) • Y) := by
    unfold gradientTerm Dfw
    rw [Ad_smul, ← Ad_mul]
  have hs₀ (M : Mat) : hs ((a : ℂ)⁻¹ • M) = a⁻¹ * hs M := by
    rw [RegularAverages.hs_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hs₁ (s : ℝ) (M : Mat) : hs ((s : ℂ) • M) = |s| * hs M := by
    rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
  have hδ : |b' - b| * hs Z ≤ 1280 * a / c.ac * hs Z :=
    mul_le_mul_of_nonneg_right hb (hs_nonneg _)
  rw [hterm, hs₀]
  by_cases hzero : b = 0 ∨ b' = 0
  · have he : hs ((b' : ℂ) • X - (b : ℂ) • Y) = |b' - b| * hs Z := by
      rcases hzero with h | h
      · rw [h, Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, hs₁, hX]
      · rw [h, Complex.ofReal_zero, zero_smul, zero_sub, SupportCont.hs_neg, hs₁, hY,
          zero_sub, abs_neg]
    rw [he]
    calc a⁻¹ * (|b' - b| * hs Z) ≤ a⁻¹ * (1280 * a / c.ac * hs Z) :=
        mul_le_mul_of_nonneg_left hδ (inv_nonneg.mpr ha.le)
      _ = 1280 * c.ac⁻¹ * hs Z := by field_simp [ha.ne']
      _ ≤ _ := by
        have hz := hs_nonneg Z
        have hc := (LBond.ac_pos c).le
        gcongr
        norm_num
  have hnon : b ≠ 0 ∧ b' ≠ 0 := not_or.mp hzero
  have hj : c.scale ≠ 0 := by
    intro hj
    have hxpos (z : Fine) (hz : coefficient S c i z ≠ 0) : z = crd S 0 c.1.2.1 := by
      by_contra hd
      exact hz (by simp [coefficient, hj, hd])
    exact unit_ne_same S x κ ((hxpos _ hnon.2).trans (hxpos _ hnon.1).symm)
  have hloop : hs (((A * B⁻¹ : GLN) : Mat) - 1) ≤ 9 * (S.L : ℝ) ^ 2 * εp * (a / c.ac) :=
    hstrip hj hnon.1 hnon.2
  have hXY : X = Ad (A * B⁻¹) Y := by
    change Ad A Z = Ad (A * B⁻¹) (Ad B Z)
    rw [← Ad_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hdiff : hs (X - Y) ≤ 2 * Real.sqrt N *
      (9 * (S.L : ℝ) ^ 2 * εp * (a / c.ac)) * hs Z := by
    rw [hXY]
    refine (hs_adjoint_difference _
      (G.unitary _ (G.carrier.mul_mem hAg (G.carrier.inv_mem hBg))) _).trans ?_
    rw [hY]
    gcongr
    exact hs_nonneg _
  have hsplit : (b' : ℂ) • X - (b : ℂ) • Y =
      ((b' - b : ℝ) : ℂ) • X + (b : ℂ) • (X - Y) := by
    rw [Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (hs_add_le _ _) (inv_nonneg.mpr ha.le)).trans ?_
  rw [hs₁, hs₁, hX, mul_add,
    show ∀ t s : ℝ, a⁻¹ * (t * s) = t / a * s by intro t s; ring]
  apply TestFieldStrip.term_bound ha (LBond.ac_pos c) (by norm_num) (hs_nonneg _)
    (Real.sqrt_nonneg _) hb hb₀ le_rfl _ hsmall (by positivity)
  rw [show a⁻¹ * (|b| * hs (X - Y)) = |b| / a * hs (X - Y) by ring]
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left hdiff (show 0 ≤ |b| / a by positivity))

/-- The local Hilbert–Schmidt estimate for a differentiated transported bump
from the plaquette bound of the manuscript. -/
theorem gradientTerm_bound [NeZero N] {G : GaugeGroup N}
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 18 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
      (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2))
    (c : LBond S) (i κ : Fin 4) (x : Fine) (Z : Mat) :
    hs (gradientTerm S U c i κ x Z) ≤ 2 * 1280 * c.ac⁻¹ * hs Z :=
  gradientTerm_bound_of_strip S U hU hε hsmall c i κ x Z fun hj hx _ =>
    transport_strip_small S hRM U (fun i z => G.unitary _ (hU i z)) hε hP c hj hx κ

/-! ### Summation of the differentiated bump terms -/

local notation "FineBond" => Fin 4 × Fine
local notation "DerivativeIndex" => Fin 4 × FineBond

private noncomputable def directionalSupport (c : LBond S) (κ : Fin 4) : Finset FineBond := by
  classical
  exact bumpSupport S c ∪ (bumpSupport S c).image (fun b => (b.1, b.2 - unit _ κ))

private lemma mem_directionalSupport {c : LBond S} {κ : Fin 4} {b : FineBond} :
    b ∈ directionalSupport S c κ ↔
      coefficient S c b.1 b.2 ≠ 0 ∨ coefficient S c b.1 (b.2 + unit _ κ) ≠ 0 := by
  classical
  simp only [directionalSupport, Finset.mem_union, mem_bumpSupport, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b', hb, he⟩
    have hi := congrArg (fun d : FineBond => d.1) he
    have hx' := congrArg (fun d : FineBond => d.2) he
    change b'.1 = b.1 at hi
    change b'.2 - unit _ κ = b.2 at hx'
    have hx := sub_eq_iff_eq_add.mp hx'
    simpa only [hi, hx] using hb
  · intro hb
    exact ⟨(b.1, b.2 + unit _ κ), hb, Prod.ext rfl (add_sub_cancel_right _ _)⟩

private noncomputable def gradientSupport (c : LBond S) : Finset DerivativeIndex := by
  classical
  exact (Finset.univ : Finset (Fin 4)).biUnion fun κ =>
    (directionalSupport S c κ).image (Prod.mk κ)

private lemma mem_gradientSupport {c : LBond S} {b : DerivativeIndex} :
    b ∈ gradientSupport S c ↔ coefficient S c b.2.1 b.2.2 ≠ 0 ∨
      coefficient S c b.2.1 (b.2.2 + unit _ b.1) ≠ 0 := by
  classical
  simp only [gradientSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨κ, b', hb, rfl⟩
    exact (mem_directionalSupport S).1 hb
  · intro hb
    exact ⟨b.1, b.2, (mem_directionalSupport S).2 hb, rfl⟩

private lemma gradientSupport_weight (c : LBond S) :
    ∑ _ ∈ gradientSupport S c, SequenceAverages.a0 S ^ 4 ≤ 8 * c.ac ^ 4 := by
  classical
  have hd (κ : Fin 4) : (directionalSupport S c κ).card ≤ 2 * (S.L ^ c.scale) ^ 4 := by
    unfold directionalSupport
    refine (Finset.card_union_le _ _).trans ?_
    have h := bumpSupport_card S c
    have hi := (Finset.card_image_le (f := fun b : FineBond => (b.1, b.2 - unit _ κ))
      (s := bumpSupport S c)).trans h
    omega
  have hc : (gradientSupport S c).card ≤ 8 * (S.L ^ c.scale) ^ 4 := by
    unfold gradientSupport
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ κ : Fin 4, 2 * (S.L ^ c.scale) ^ 4 :=
        Finset.sum_le_sum fun κ _ => Finset.card_image_le.trans (hd κ)
      _ = _ := by simp [Finset.sum_const]; ring
  rw [Finset.sum_const, nsmul_eq_mul]
  have he : c.ac = (S.L : ℝ) ^ c.scale * SequenceAverages.a0 S := rfl
  have h : ((gradientSupport S c).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 := by
    exact_mod_cast hc
  calc
    _ ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 * SequenceAverages.a0 S ^ 4 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [he]; ring

/-- Sum the differentiated bump estimate using the overlap bound. -/
theorem field_gradient_bound_of_terms [NeZero N]
    (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat)
    (hTerm : ∀ (c : LBond S) (i κ : Fin 4) (x : Fine),
      hs (gradientTerm S U c i κ x (ν c)) ≤ 2 * 1280 * c.ac⁻¹ * hs (ν c)) :
    (∑ κ : Fin 4, ∑ i : Fin 4, ∑ x : Fine, SequenceAverages.a0 S ^ 4 *
        hs2 (Dfw (SequenceAverages.a0 S : ℂ) U κ (field S U ν i) x)) ≤
      128 * (1280 : ℝ) ^ 2 * ∑ c, c.ac ^ 2 * hs2 (ν c) := by
  classical
  let F (b : DerivativeIndex) := hs (Dfw (SequenceAverages.a0 S : ℂ) U b.1 (field S U ν b.2.1) b.2.2)
  have hF (b : DerivativeIndex) : |F b| ≤
      ∑ c ∈ Finset.univ.filter (fun c => b ∈ gradientSupport S c), 2 * 1280 * c.ac⁻¹ * hs (ν c) := by
    let T (c : LBond S) := gradientTerm S U c b.2.1 b.1 b.2.2 (ν c)
    have he : Dfw (SequenceAverages.a0 S : ℂ) U b.1 (field S U ν b.2.1) b.2.2 = ∑ c, T c := by
      unfold Dfw field T gradientTerm
      rw [← RelativeAverage.AdL_apply, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      simp only [RelativeAverage.AdL_apply, Dfw]
    have hz (c : LBond S) (hc : b ∉ gradientSupport S c) : T c = 0 := by
      have hc' := (not_or.mp (fun h => hc ((mem_gradientSupport S).2 h)))
      have h₀ : coefficient S c b.2.1 b.2.2 = 0 := not_not.mp hc'.1
      have h₁ : coefficient S c b.2.1 (b.2.2 + unit _ b.1) = 0 := not_not.mp hc'.2
      simp [T, gradientTerm, Dfw, h₀, h₁, Ad]
    unfold F
    rw [abs_of_nonneg (hs_nonneg _), he]
    calc
      _ ≤ ∑ c, hs (T c) := RegularAverages.hs_sum_le _ _
      _ = ∑ c ∈ Finset.univ.filter (fun c => b ∈ gradientSupport S c), hs (T c) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
        rw [hz c (by simpa using hc), RegularAverages.hs_zero']
      _ ≤ _ := Finset.sum_le_sum fun c _ =>
        hTerm c b.2.1 b.1 b.2.2
  have hcount (b : DerivativeIndex) :
      (Finset.univ.filter (fun c => b ∈ gradientSupport S c)).card ≤ 4 := by
    have he : Finset.univ.filter (fun c => b ∈ gradientSupport S c) =
        contributingBumps S b.2.1 b.2.2 ∪ contributingBumps S b.2.1 (b.2.2 + unit _ b.1) := by
      ext c
      simp [mem_gradientSupport]
    rw [he]
    exact difference_coefficient_count S b.2.1 b.1 b.2.2
  have h := TestField.field_grad (gradientSupport S)
    (fun _ => SequenceAverages.a0 S ^ 4) LBond.ac F (fun c => hs (ν c))
    (fun _ => by positivity) (fun _ => hs_nonneg _) LBond.ac_pos
    (show 0 ≤ (1280 : ℝ) by norm_num) hF hcount (gradientSupport_weight S)
  simpa only [Fintype.sum_prod_type, F, hs_sq] using h

/-- The covariant gradient estimate of `cor:test-field`(i) for the concrete
multiscale field. -/
theorem field_gradient_bound [NeZero N] {G : GaugeGroup N}
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 18 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
      (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2))
    (ν : LBond S → Mat) :
    (∑ κ : Fin 4, ∑ i : Fin 4, ∑ x : Fine, SequenceAverages.a0 S ^ 4 *
        hs2 (Dfw (SequenceAverages.a0 S : ℂ) U κ (field S U ν i) x)) ≤
      128 * (1280 : ℝ) ^ 2 * ∑ c, c.ac ^ 2 * hs2 (ν c) :=
  field_gradient_bound_of_terms S U ν fun c i κ x =>
    gradientTerm_bound S hRM U hU hε hsmall hP c i κ x (ν c)

end LayerBump
end BlockFormDirichlet
end CoreLean

