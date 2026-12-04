import CoreLean.BlockFormBumpCube

/-! The exact region used by a retained averaging row on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths Blocks
  BlockFormDirichlet LayerBump SFBounds SmallFieldBlocks BlockHolonomies
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)

private def currentRowOrigin (c : LBond S) : Fine :=
  ofs (initialFine S c) (fun _ => -(half S.L c.scale : ℤ))

private def currentRowWidth (c : LBond S) (i : Fin 4) : ℕ :=
  if i = c.val.2.2 then 2 * S.L ^ c.scale else S.L ^ c.scale

private def currentRowStep (c : LBond S) : Fin 4 → ℤ :=
  Pi.single c.val.2.2 ((S.L ^ c.scale : ℕ) : ℤ)

private theorem currentRow_ynext (c : LBond S) :
    ynext S c.scale (initialFine S c) c.val.2.2 =
      ofs (initialFine S c) (currentRowStep S c) := by
  funext i
  by_cases hi : i = c.val.2.2 <;> simp [ynext, ofs, currentRowStep, unit, hi, smul_eq_mul]

private theorem currentRow_pt (c : LBond S) (m : Fin 4 → ℕ) :
    pt (currentRowOrigin S c) m =
      ofs (initialFine S c) (fun i => (m i : ℤ) - (half S.L c.scale : ℤ)) := by
  funext i
  simp only [pt, currentRowOrigin, ofs, Pi.add_apply, Int.cast_neg, Int.cast_sub, Int.cast_natCast]
  abel

private theorem currentRow_half (c : LBond S) :
    (2 : ℤ) * (half S.L c.scale : ℤ) + 1 = ((S.L ^ c.scale : ℕ) : ℤ) := by
  exact_mod_cast two_half_add_one S.L_odd c.scale

private theorem currentRow_cell_offset {j : ℕ} {x y : Fine}
    (hx : x ∈ Blk S.toDomSeq j y) :
    ∃ w : Fin 4 → ℤ, (∀ i, (w i).natAbs ≤ half S.L j) ∧ x = ofs y w := by
  let w (i : Fin 4) := (x i - y i).valMinAbs
  refine ⟨w, fun i => cd_le_of_mem (S := S.toDomSeq) hx i, ?_⟩
  funext i
  simp only [ofs, Pi.add_apply, w, ZMod.coe_valMinAbs]
  abel

-- The two adjacent blocks form one integer rectangle of width 2L^j along the bond.
private theorem currentRow_coordinate (c : LBond S) (x : Fine) :
    x ∈ Xc S c.scale (initialFine S c) c.val.2.2 ↔
      ∃ m : Fin 4 → ℕ, CoreLean.InBox (currentRowWidth S c) m ∧
        x = pt (currentRowOrigin S c) m := by
  let y := initialFine S c
  let j := c.scale
  let μ := c.val.2.2
  let h : ℤ := half S.L j
  let l : ℤ := (S.L ^ j : ℕ)
  have hl : 2 * h + 1 = l := currentRow_half S c
  have hpos : 0 < l := by dsimp only [l]; exact_mod_cast pow_pos S.Lpos j
  constructor
  · intro hx
    obtain ⟨t, ht, hcell⟩ : ∃ t : Fin 4 → ℤ,
        (t = 0 ∨ t = currentRowStep S c) ∧ x ∈ Blk S.toDomSeq j (ofs y t) := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨0, Or.inl rfl, by simpa only [ofs_zero] using hx⟩
      · exact ⟨currentRowStep S c, Or.inr rfl, currentRow_ynext S c ▸ hx⟩
    obtain ⟨w, hw, hrep⟩ := currentRow_cell_offset S hcell
    have hcoord (i : Fin 4) : 0 ≤ t i + w i + h ∧
        t i + w i + h < (currentRowWidth S c i : ℤ) := by
      have hwi := hw i
      change (w i).natAbs ≤ half S.L j at hwi
      have ht' : t i = 0 ∨ t i = if i = μ then l else 0 := by
        rcases ht with ht | ht
        · left; simp [ht]
        · right; rw [ht]; simp [currentRowStep, μ, l, j, Pi.single_apply]
      have hwidth : (currentRowWidth S c i : ℤ) = if i = μ then 2 * l else l := by
        by_cases hi : i = μ <;> simp [currentRowWidth, hi, l, j, μ]
      rw [hwidth]
      split_ifs at ht' ⊢ <;> omega
    let m (i : Fin 4) := (t i + w i + h).toNat
    refine ⟨m, fun i => ?_, ?_⟩
    · have hi := hcoord i
      change (t i + w i + h).toNat < currentRowWidth S c i
      omega
    · rw [hrep, ofs_ofs, currentRow_pt]
      congr 1
      funext i
      change t i + w i = (m i : ℤ) - h
      rw [show (m i : ℤ) = t i + w i + h from Int.toNat_of_nonneg (hcoord i).1]
      omega
  · rintro ⟨m, hm, rfl⟩
    let w : Fin 4 → ℤ := fun i => (m i : ℤ) - h
    have hw (i : Fin 4) : -h ≤ w i ∧ w i < (if i = μ then 2 * l else l) - h := by
      have hi : ((m i : ℕ) : ℤ) < (currentRowWidth S c i : ℤ) := by exact_mod_cast hm i
      have hwidth : (currentRowWidth S c i : ℤ) = if i = μ then 2 * l else l := by
        by_cases he : i = μ <;> simp [currentRowWidth, he, l, j, μ]
      rw [hwidth] at hi
      exact ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩
    rw [currentRow_pt]
    change ofs y w ∈ _
    have hmap (z : Fine) (hz : Blocks.InLat S.L j z) (v : Fin 4 → ℤ)
        (hv : ∀ i, -h ≤ v i ∧ v i ≤ h) : ofs z v ∈ Blk S.toDomSeq j z :=
      add_mem_Blk S c.property.1 hz v hv
    by_cases hleft : (m μ : ℤ) < l
    · refine Finset.mem_union.mpr (Or.inl (hmap y (initialFine_inLat S c) w ?_))
      intro i
      refine ⟨(hw i).1, ?_⟩
      by_cases hi : i = μ
      · subst i; dsimp only [w]; omega
      · have he := (hw i).2
        rw [if_neg hi] at he
        omega
    · let v := w - currentRowStep S c
      have hv (i : Fin 4) : -h ≤ v i ∧ v i ≤ h := by
        have hi := hw i
        by_cases he : i = μ
        · subst i
          have hstep : currentRowStep S c μ = l := by simp [currentRowStep, μ, l, j]
          change -h ≤ w μ - currentRowStep S c μ ∧ w μ - currentRowStep S c μ ≤ h
          rw [hstep]
          simp only [ite_eq_left rfl] at hi
          have hmu : w μ = (m μ : ℤ) - h := rfl
          omega
        · have hdiff : v i = w i := by simp [v, currentRowStep, μ, he]
          rw [if_neg he] at hi
          rw [hdiff]
          omega
      have hc := hmap (ynext S j y μ) (inLat_ynext S (initialFine_inLat S c) μ) v hv
      apply Finset.mem_union.mpr
      right
      have he : ofs (ynext S j y μ) v = ofs y w := by
        rw [currentRow_ynext S c, ofs_ofs]
        congr 1
        dsimp [v]
        abel
      rwa [he] at hc

private theorem currentRow_width_le (c : LBond S) (i : Fin 4) :
    currentRowWidth S c i ≤ 2 * S.L ^ c.scale := by
  unfold currentRowWidth
  split_ifs <;> omega

private theorem currentRow_bondCoords (c : LBond S) (i : Fin 4) {x : Fine}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2)
    (hx' : x + unit _ i ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
    ∃ m : Fin 4 → ℕ, CoreLean.InBox (currentRowWidth S c) m ∧
      m i + 1 < currentRowWidth S c i ∧ x = pt (currentRowOrigin S c) m := by
  obtain ⟨m, hm, he⟩ := (currentRow_coordinate S c x).mp hx
  obtain ⟨m', hm', he'⟩ := (currentRow_coordinate S c _).mp hx'
  refine ⟨m, hm, ?_, he⟩
  rw [he, pt_add_unit] at he'
  have hei := congrFun he' i
  simp only [pt, Function.update_self, add_right_inj] at hei
  rw [ZMod.natCast_eq_natCast_iff'] at hei
  have hN := fineSize_ge S (j := c.scale) c.property.1
  have hpos := pow_pos S.Lpos c.scale
  have hwi := currentRow_width_le S c i
  have hmi := hm i
  have hm'i := hm' i
  rw [Nat.mod_eq_of_lt (show m i + 1 < SequenceAverages.N0 S by omega),
    Nat.mod_eq_of_lt (show m' i < SequenceAverages.N0 S by omega)] at hei
  omega

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg" => Config N (SequenceAverages.N0 S)

private theorem currentRow_boxData {G : GaugeGroup N} (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (c : LBond S) {α : ℝ}
    (hP : PlaqBoundHS U (Xc S c.scale (initialFine S c) c.val.2.2) α) :
    BoxData U (currentRowOrigin S c) (currentRowWidth S c) α := by
  refine ⟨fun _ _ _ _ => G.unitary _ (hU _ _), ?_⟩
  intro m i j hij hm hi hj
  have hbox (m' : Fin 4 → ℕ) (hm' : CoreLean.InBox (currentRowWidth S c) m') :
      pt (currentRowOrigin S c) m' ∈ Xc S c.scale (initialFine S c) c.val.2.2 :=
    (currentRow_coordinate S c _).mpr ⟨m', hm', rfl⟩
  have hnext {m' : Fin 4 → ℕ} (hm' : CoreLean.InBox (currentRowWidth S c) m')
      {ν : Fin 4} (hν : m' ν + 1 < currentRowWidth S c ν) :
      CoreLean.InBox (currentRowWidth S c) (Function.update m' ν (m' ν + 1)) := by
    intro κ
    by_cases hk : κ = ν
    · subst κ
      simpa only [Function.update_self] using hν
    · rw [Function.update_of_ne hk]
      exact hm' κ
  have hi' := hnext hm hi
  have hj' := hnext hm hj
  have hij' : (Function.update m i (m i + 1)) j + 1 < currentRowWidth S c j := by
    rw [Function.update_of_ne (ne_of_gt hij)]
    exact hj
  apply hP i j (pt (currentRowOrigin S c) m)
  refine ⟨hbox m hm, ?_, ?_, ?_⟩
  · rw [pt_add_unit]
    exact hbox _ hi'
  · rw [pt_add_unit]
    exact hbox _ hj'
  · rw [pt_add_unit, pt_add_unit]
    exact hbox _ (hnext hi' hij')

private theorem currentRow_treeGauge_mem {G : GaugeGroup N} (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (x₀ x : Fine) : treeGauge U x₀ x ∈ G.carrier := by
  have hl (w : Fin 4 → ℕ) (i : Fin 4) : ∀ k, lineProd U x₀ w i k ∈ G.carrier := by
    intro k
    induction k with
    | zero => rw [lineProd_zero]; exact G.carrier.one_mem
    | succ k ih => rw [lineProd_succ]; exact G.carrier.mul_mem ih (hU _ _)
  unfold treeGauge treeHol
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (hl _ _ _) (hl _ _ _))
    (hl _ _ _)) (hl _ _ _)

-- The cube gauge uses only the plaquettes with corners in the two retained blocks.
/-- Small row logarithms from the exact averaging support, for both bond orientations. -/
theorem currentRow_gauge_logs {G : GaugeGroup N} (U : Cfg) (hU : LatticeKappa.IsGField G U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 / 4)
    (c : LBond S) (hc : 0 < c.scale)
    (hP : PlaqBoundHS U (Xc S c.scale (initialFine S c) c.val.2.2)
      (εp * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2)) :
    ∃ u : Fine → GLN, (∀ x, u x ∈ G.carrier) ∧
      ∀ d : Bond (SequenceAverages.N0 S),
        d.site ∈ Xc S c.scale (initialFine S c) c.val.2.2 →
        d.plus ∈ Xc S c.scale (initialFine S c) c.val.2.2 →
        ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
          ‖X‖ ≤ 19 * Real.sqrt N * (S.L : ℝ)^2 * εp * ((S.L : ℝ)^c.scale)⁻¹ := by
  let u := treeGauge U (currentRowOrigin S c)
  refine ⟨u, fun x => currentRow_treeGauge_mem S U hU _ x, ?_⟩
  let r := (S.L : ℝ)^c.scale
  let α := (S.L : ℝ)^2 * εp * r⁻¹^2
  let δ := 12 * Real.sqrt N * (S.L : ℝ)^2 * εp * r⁻¹
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hr : 0 < r := pow_pos (by linarith) _
  have hp : 0 < sp S.L S.k (c.scale - 1) := Lattices.sp_pos S.Lpos _
  have hstep : r * a0 S = S.L * sp S.L S.k (c.scale - 1) := by
    change sp S.L S.k c.scale = S.L * sp S.L S.k (c.scale - 1)
    rw [← SeqDom.sp_succ, Nat.sub_add_cancel hc]
  have hpl : PlaqBoundHS U (Xc S c.scale (initialFine S c) c.val.2.2) α := by
    have he : a0 S / sp S.L S.k (c.scale - 1) = S.L * r⁻¹ := by
      field_simp
      nlinarith only [hstep]
    rw [he] at hP
    have he' : εp * ((S.L : ℝ) * r⁻¹)^2 = α := by dsimp [α]; ring
    rwa [he'] at hP
  have hwidth₀ (i : Fin 4) : currentRowWidth S c i ≤ 4 * S.L ^ c.scale :=
    (currentRow_width_le S c i).trans (by omega)
  have hwidth (i : Fin 4) : currentRowWidth S c i ≤ SequenceAverages.N0 S :=
    (hwidth₀ i).trans ((by omega : 4 * S.L ^ c.scale ≤ 6 * S.L ^ c.scale).trans
      (fineSize_ge S c.property.1))
  have hδ : δ ≤ 1 / 4 := by
    refine (mul_le_of_le_one_right (by positivity) ?_).trans hsmall
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hpos (i : Fin 4) (x : Fine)
      (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2)
      (hx' : x + unit _ i ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, (U.gauge u) i x = expU (Complex.I • X) ∧
        ‖X‖ ≤ 19 * Real.sqrt N * (S.L : ℝ)^2 * εp * r⁻¹ := by
    obtain ⟨m, hm, hi, rfl⟩ := currentRow_bondCoords S c i hx hx'
    let W := (U.gauge u) i (pt (currentRowOrigin S c) m)
    have hw : ‖(W : Mat) - 1‖ ≤ δ := by
      have h := (cube_gauge hwidth₀ hwidth (by dsimp [α]; positivity)
        (currentRow_boxData S U hU c hpl) hm hi).2
      refine h.trans (le_of_eq ?_)
      push_cast
      change 3 * Real.sqrt N * (4 * r) * α = δ
      dsimp only [α, δ]
      field_simp
      <;> ring
    have hw' : ‖(W : Mat) - 1‖ < 1 := hw.trans_lt (hδ.trans_lt (by norm_num))
    let X := -Complex.I • LogM (W : Mat)
    refine ⟨X, ?_, ?_⟩
    · apply Units.ext
      rw [expU_val, show Complex.I • X = LogM (W : Mat) by
        rw [show X = -Complex.I • LogM (W : Mat) from rfl, smul_smul, mul_neg,
          Complex.I_mul_I, neg_neg, one_smul], exp_LogM hw']
    · have he : ‖LogM (W : Mat)‖ ≤ ‖(W : Mat) - 1‖ / (1 - ‖(W : Mat) - 1‖) :=
        BakerCampbellHausdorff.norm_log1p_le_div (𝕂 := ℂ) hw'
      change ‖-Complex.I • LogM (W : Mat)‖ ≤ _
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine he.trans ?_
      calc
        _ ≤ ‖(W : Mat) - 1‖ / (3 / 4) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith [hw.trans hδ])
        _ ≤ δ / (3 / 4) := div_le_div_of_nonneg_right hw (by norm_num)
        _ ≤ _ := by
          dsimp [δ]
          nlinarith only [show 0 ≤ Real.sqrt N * (S.L : ℝ)^2 * εp * r⁻¹ by positivity]
  intro d h₀ h₁
  rcases d with ⟨x, i, p⟩
  cases p
  · change x - unit _ i ∈ Xc S c.scale (initialFine S c) c.val.2.2 at h₁
    obtain ⟨X, hX, hXn⟩ := hpos i (x - unit _ i) h₁ (by simpa only [sub_add_cancel] using h₀)
    refine ⟨-X, ?_, by simpa only [norm_neg] using hXn⟩
    change ((U.gauge u) i (x - unit _ i))⁻¹ = _
    rw [hX, expU_inv, smul_neg]
  · exact hpos i x h₀ h₁

private theorem currentRow_center_inSupport (c : LBond S) :
    initialFine S c ∈ Xc S c.scale (initialFine S c) c.val.2.2 := by
  apply Finset.mem_union.mpr
  left
  have e := add_mem_Blk S c.property.1 (initialFine_inLat S c) (fun _ => (0 : ℤ))
    (fun _ => ⟨by omega, by positivity⟩)
  have hzero : (fun _ : Fin 4 => ((0 : ℤ) : ZMod (SequenceAverages.N0 S))) = (0 : Fine) := by
    funext i
    simp
  rw [hzero, add_zero] at e
  exact e

/-- The shortest coordinate path in the ordering used for the transported tests. -/
def currentRowPath (x y : Fine) : List (Bond (SequenceAverages.N0 S)) :=
  stair x (fun i => (y i - x i).valMinAbs) [3, 2, 1, 0] 0

theorem currentRow_path_endpoints (x y : Fine) :
    Chain x (currentRowPath S x y) ∧ endpt x (currentRowPath S x y) = y := by
  let v : Fin 4 → ℤ := fun i => (y i - x i).valMinAbs
  have h := chain_endpt_stair x v [3, 2, 1, 0] 0
  have hoff : offs v [3, 2, 1, 0] = v := by
    funext i
    fin_cases i <;> simp [offs]
  simp only [ofs_zero, hoff, zero_add] at h
  refine ⟨h.1, h.2.trans ?_⟩
  funext i
  simp only [ofs, Pi.add_apply, v, ZMod.coe_valMinAbs]
  abel

private theorem currentRow_path_displacement (c : LBond S) {x y : Fine}
    {m n : Fin 4 → ℕ}
    (hm : ∀ i, m i < currentRowWidth S c i)
    (hn : ∀ i, n i < currentRowWidth S c i)
    (hmx : x = pt (currentRowOrigin S c) m)
    (hny : y = pt (currentRowOrigin S c) n) (i : Fin 4) :
    (y i - x i).valMinAbs = (n i : ℤ) - m i := by
  let l : ℤ := (S.L ^ c.scale : ℕ)
  have hsize : (6 : ℤ) * l ≤ (SequenceAverages.N0 S : ℤ) := by
    dsimp only [l]
    exact_mod_cast (fineSize_ge S c.property.1)
  have hwi : (currentRowWidth S c i : ℤ) ≤ 2 * l := by
    dsimp only [l]
    exact_mod_cast (currentRow_width_le S c i)
  have hEq : y i - x i = (((n i : ℤ) - (m i : ℤ) : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    rw [hmx, hny, currentRow_pt, currentRow_pt]
    simp only [ofs, Pi.add_apply, Int.cast_sub]
    abel
  rw [hEq]
  have hmi : (m i : ℤ) < (currentRowWidth S c i : ℤ) := by exact_mod_cast hm i
  have hni : (n i : ℤ) < (currentRowWidth S c i : ℤ) := by exact_mod_cast hn i
  exact Blocks.valMinAbs_intCast (t := (n i : ℤ) - m i) (by omega) (by omega)

/-- The connecting path of two sites in a row box has length at most `8L^j`. -/
theorem currentRow_path_length (c : LBond S) {x y : Fine}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2)
    (hy : y ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
    (currentRowPath S x y).length ≤ 8 * S.L ^ c.scale := by
  obtain ⟨m, hm, hmx⟩ := (currentRow_coordinate S c x).mp hx
  obtain ⟨n, hn, hny⟩ := (currentRow_coordinate S c y).mp hy
  have h (i : Fin 4) : ((y i - x i).valMinAbs).natAbs ≤ 2 * S.L ^ c.scale := by
    rw [currentRow_path_displacement S c hm hn hmx hny]
    have hmi := hm i
    have hni := hn i
    have hw := currentRow_width_le S c i
    omega
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  rw [currentRowPath, length_stair]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

-- Reduce the displacement in the lifted rectangle before reading its path vertices.
/-- A coordinate path between sites of the averaging box stays in the
same two endpoint blocks. -/
theorem currentRow_path_mem (c : LBond S) {x y : Fine}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2)
    (hy : y ∈ Xc S c.scale (initialFine S c) c.val.2.2)
    {d : Bond (SequenceAverages.N0 S)} (hd : d ∈ currentRowPath S x y) :
    d.site ∈ Xc S c.scale (initialFine S c) c.val.2.2 ∧
      d.plus ∈ Xc S c.scale (initialFine S c) c.val.2.2 := by
  let v : Fin 4 → ℤ := fun i => (y i - x i).valMinAbs
  obtain ⟨m, hm, hmx⟩ := (currentRow_coordinate S c x).mp hx
  obtain ⟨n, hn, hny⟩ := (currentRow_coordinate S c y).mp hy
  have hdisp (i : Fin 4) : v i = (n i : ℤ) - m i :=
    currentRow_path_displacement S c hm hn hmx hny i
  have hsites (p : Fin 4 → ℤ) (hp : Partial 0 v [3, 2, 1, 0] p) :
      ofs x p ∈ Xc S c.scale (initialFine S c) c.val.2.2 := by
    have hm' (i : Fin 4) : 0 ≤ (m i : ℤ) + p i ∧
        (m i : ℤ) + p i < (currentRowWidth S c i : ℤ) := by
      have hmi : (m i : ℤ) < (currentRowWidth S c i : ℤ) := by exact_mod_cast hm i
      have hni : (n i : ℤ) < (currentRowWidth S c i : ℤ) := by exact_mod_cast hn i
      have hi : i ∈ ([3, 2, 1, 0] : List (Fin 4)) := by fin_cases i <;> decide
      have e := (hp i).2 hi
      simp only [LatticePaths.Btw, Pi.zero_apply, sub_zero, hdisp] at e
      rcases le_total 0 ((n i : ℤ) - (m i : ℤ)) with he | he
      · rw [min_eq_left he, max_eq_right he] at e
        omega
      · rw [min_eq_right he, max_eq_left he] at e
        omega
    let q (i : Fin 4) := ((m i : ℤ) + p i).toNat
    refine (currentRow_coordinate S c _).mpr ⟨q, fun i => ?_, ?_⟩
    · have hq := hm' i
      change ((m i : ℤ) + p i).toNat < currentRowWidth S c i
      omega
    · rw [hmx, currentRow_pt, currentRow_pt, ofs_ofs]
      congr 1
      funext i
      change (m i : ℤ) - (half S.L c.scale : ℤ) + p i =
        (q i : ℤ) - (half S.L c.scale : ℤ)
      rw [show (q i : ℤ) = (m i : ℤ) + p i from Int.toNat_of_nonneg (hm' i).1]
      ring
  obtain ⟨p, q, hp, hq, h₀, h₁⟩ :=
    mem_stair x v _ 0 (by decide) d hd
  exact ⟨h₀ ▸ hsites p hp, h₁ ▸ hsites q hq⟩

theorem currentRow_transport_mem (c : LBond S) {x : Fine}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2)
    {d : Bond (SequenceAverages.N0 S)} (hd : d ∈ transportPath S c x) :
    d.site ∈ Xc S c.scale (initialFine S c) c.val.2.2 ∧
      d.plus ∈ Xc S c.scale (initialFine S c) c.val.2.2 :=
  currentRow_path_mem S c hx (currentRow_center_inSupport S c) hd

theorem coefficient_mem_currentRow (c : LBond S) (hj : c.scale ≠ 0)
    {i : Fin 4} {x : Fine} (hx : coefficient S c i x ≠ 0) :
    x ∈ Xc S c.scale (initialFine S c) c.val.2.2 := by
  have hcell := (coefficient_support_pos S c hj hx).2.1
  apply (mem_Xc_iff S c.property.1 (initialFine_inLat S c) c.val.2.2 x).mpr
  rw [ef_initialFine]
  by_cases hc : c.val.2.1 ∈ S.Ω c.scale
  · left
    change S.ef x ∈ S.Δy (c.scale, c.val.2.1)
    simpa only [center, ite_eq_left hc] using hcell
  · right
    change S.ef x ∈ S.Δy (c.scale, S.bend c.scale c.val.2.1 c.val.2.2)
    simpa only [center, ite_eq_right hc] using hcell

end

end CoreLean.RetainedVariational
