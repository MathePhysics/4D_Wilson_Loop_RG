module

public import CoreLean.BlockFormBumpSameScale
public import CoreLean.BlockFormErrorNorm
public import CoreLean.CubeGauge

@[expose] public section

/-! The fine-lattice box about a row bond, used to choose the local gauge for
its same-scale averaging error. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds SmallFieldBlocks LatticePaths Blocks
  BlockHolonomies

variable (S : SeqDom)

local notation "Fine" => Site (SequenceAverages.N0 S)

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

def rowBoxLo (b : LBond S) (i : Fin 4) : ℤ :=
  -((S.L ^ b.scale : ℕ) : ℤ) - if i = b.1.2.2 then 0 else (half S.L b.scale : ℤ)

def rowBoxHi (b : LBond S) (i : Fin 4) : ℤ :=
  if i = b.1.2.2 then 2 * ((S.L ^ b.scale : ℕ) : ℤ)
  else ((S.L ^ b.scale : ℕ) : ℤ) + (half S.L b.scale : ℤ)

private def rowStep (b : LBond S) : Fin 4 → ℤ :=
  Pi.single b.1.2.2 ((S.L ^ b.scale : ℕ) : ℤ)

/-- The integer sites within `3a_j/2` of the bond midpoint in the coordinate
box about that bond. -/
noncomputable def rowBox (b : LBond S) : Set Fine :=
  boxR (initialFine S b) (rowBoxLo S b) (rowBoxHi S b)

private lemma terminal_eq_ofs (b : LBond S) :
    ynext S b.scale (initialFine S b) b.1.2.2 = ofs (initialFine S b) (rowStep S b) := by
  funext i
  by_cases hi : i = b.1.2.2 <;>
    simp [ynext, ofs, rowStep, unit, hi, smul_eq_mul]

lemma cell_offset {j : ℕ} {x y : Fine} (hx : x ∈ Blk S.toDomSeq j y) :
    ∃ w : Fin 4 → ℤ, (∀ i, (w i).natAbs ≤ half S.L j) ∧ x = ofs y w := by
  let w (i : Fin 4) := (x i - y i).valMinAbs
  refine ⟨w, fun i => cd_le_of_mem (S := S.toDomSeq) hx i, ?_⟩
  funext i
  simp only [ofs, Pi.add_apply, w, ZMod.coe_valMinAbs]
  abel

private lemma rowBox_of_offset (b : LBond S) (t w : Fin 4 → ℤ)
    (ht : t = 0 ∨ t = rowStep S b) (hw : ∀ i, (w i).natAbs ≤ half S.L b.scale) :
    LatticePaths.InBox (rowBoxLo S b) (rowBoxHi S b) (t + w) := by
  intro i
  have hw' := hw i
  have hh : (2 : ℤ) * (half S.L b.scale : ℤ) + 1 = ((S.L ^ b.scale : ℕ) : ℤ) := by
    exact_mod_cast two_half_add_one S.L_odd b.scale
  rcases ht with rfl | rfl <;> by_cases hi : i = b.1.2.2 <;>
    simp only [rowBoxLo, rowBoxHi, Pi.add_apply, Pi.zero_apply, rowStep, Pi.single_apply,
      hi, ite_true, ite_false] at hw' ⊢ <;> omega

private lemma ofs_cell (b : LBond S) {x : Fine} (t : Fin 4 → ℤ)
    (ht : t = 0 ∨ t = rowStep S b)
    (hx : x ∈ Blk S.toDomSeq b.scale (ofs (initialFine S b) t)) : x ∈ rowBox S b := by
  obtain ⟨w, hw, hrep⟩ := cell_offset S hx
  exact ⟨t + w, rowBox_of_offset S b t w ht hw, hrep.trans (ofs_ofs _ _ _)⟩

/-- The row box contains the two cells of the averaging bond. -/
theorem Xc_subset_rowBox (b : LBond S) {x : Fine}
    (hx : x ∈ Xc S b.scale (initialFine S b) b.1.2.2) : x ∈ rowBox S b := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ofs_cell S b 0 (Or.inl rfl) (by simpa only [ofs_zero] using hx)
  · exact ofs_cell S b (rowStep S b) (Or.inr rfl) (terminal_eq_ofs S b ▸ hx)

/-- Every site of the row box is within two layer spacings of the chosen
endpoint in the layer domain. -/
theorem rowBox_dist (b : LBond S) {x : Fine} (hx : x ∈ rowBox S b) :
    dist (S.ef x) (center S b) ≤ 2 * b.ac := by
  classical
  obtain ⟨w, hw, rfl⟩ := hx
  have hh : (2 : ℤ) * (half S.L b.scale : ℤ) + 1 = ((S.L ^ b.scale : ℕ) : ℤ) := by
    exact_mod_cast two_half_add_one S.L_odd b.scale
  by_cases hcenter : b.1.2.1 ∈ S.Ω b.scale
  · rw [center, ite_eq_left hcenter, ← ef_initialFine S b]
    apply dist_ofs_le S (initialFine S b) (j := b.scale)
    intro i
    have hi := hw i
    by_cases h : i = b.1.2.2 <;>
      simp only [rowBoxLo, rowBoxHi, h, ite_true, ite_false, sub_zero] at hi ⊢ <;> omega
  · have hend : S.ef (ynext S b.scale (initialFine S b) b.1.2.2) =
        S.bend b.scale b.1.2.1 b.1.2.2 := by
      rw [ef_ynext, ef_initialFine]
      rfl
    rw [center, ite_eq_right hcenter, ← hend, terminal_eq_ofs S b]
    have hsub : ofs (ofs (initialFine S b) (rowStep S b)) (w - rowStep S b) =
        ofs (initialFine S b) w := by
      rw [ofs_ofs]
      congr 1
      abel
    rw [← hsub]
    apply dist_ofs_le S (ofs (initialFine S b) (rowStep S b)) (j := b.scale)
    intro i
    have hi := hw i
    by_cases h : i = b.1.2.2 <;>
      simp only [rowBoxLo, rowBoxHi, rowStep, Pi.sub_apply, Pi.single_apply, h, ite_true,
        ite_false, sub_zero] at hi ⊢ <;> omega

/-- The plaquettes of the row box are in the previous layer. -/
theorem rowBox_mem_prev (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (b : LBond S)
    {x : Fine} (hx : x ∈ rowBox S b) : S.ef x ∈ S.Ω (b.scale - 1) := by
  apply S.layer_bonds_i_four hRM (j := b.scale) b.property.1 (center_mem_layer S b)
  exact (rowBox_dist S b hx).trans (show 2 * b.ac ≤ 3 * b.ac by linarith [LBond.ac_pos b])

/-- The actual row box of a positive-scale bond lies in the Dirichlet domain. -/
theorem rowBox_mem_dirichlet (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (b : LBond S) (hb : 0 < b.scale) {x : Fine} (hx : x ∈ rowBox S b) :
    S.ef x ∈ ΩD := by
  by_cases h1 : b.scale = 1
  · have hcen := center_mem_layer S b
    rw [h1] at hcen
    have hd := rowBox_dist S b hx
    change dist (S.ef x) (center S b) ≤ 2 * sp S.L S.k b.scale at hd
    rw [h1] at hd
    exact hD _ hcen _ hd
  · have hprev := rowBox_mem_prev S hRM b hx
    have hΩ := S.Ω_anti (show 1 ≤ b.scale - 1 by omega) hprev
    exact hD _ hΩ _ (by
      rw [dist_self]
      exact mul_nonneg (by norm_num) (SeqDom.sp_pos S.Lpos 1).le)

private lemma source_initial_offset (c : LBond S) :
    ∃ r : Fin 4 → ℤ, (∀ i, -((S.L ^ c.scale : ℕ) : ℤ) ≤ r i ∧ r i ≤ 0) ∧
      initialFine S c = ofs (crd S 0 (center S c)) r := by
  classical
  by_cases hc : c.1.2.1 ∈ S.Ω c.scale
  · refine ⟨0, ?_, ?_⟩
    · intro i
      exact ⟨neg_nonpos.mpr (Int.natCast_nonneg _), le_rfl⟩
    · simp [center, hc, initialFine, ofs_zero]
  · refine ⟨-rowStep S c, ?_, ?_⟩
    · intro i
      by_cases h : i = c.1.2.2 <;> simp [rowStep, h]
    have hcenter : crd S 0 (center S c) = ynext S c.scale (initialFine S c) c.1.2.2 := by
      apply emb_injective S.Lpos (N0_eq S)
      change S.ef (crd S 0 (center S c)) = S.ef (ynext S c.scale (initialFine S c) c.1.2.2)
      rw [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c)), ef_ynext, ef_initialFine]
      simp [center, hc, SeqDom.bend, SeqDom.shj]
    rw [hcenter, terminal_eq_ofs, ofs_ofs, add_neg_cancel, ofs_zero]
-- The endpoint lifts use the dependent lattice indices and the cut of each coordinate.
/-- A same-scale bump read by an averaging row has its whole transport path
in the row box, including both endpoints of every path bond. -/
theorem transportPath_in_rowBox (b c : LBond S) (hs : c.scale = b.scale)
    {i : Fin 4} {x : Fine} (hx : x ∈ Xc S b.scale (initialFine S b) b.1.2.2)
    (hφ : coefficient S c i x ≠ 0) {d : Bond (SequenceAverages.N0 S)}
    (hd : d ∈ transportPath S c x) : d.site ∈ rowBox S b ∧ d.plus ∈ rowBox S b := by
  classical
  have hcell := (coefficient_center_block S c hφ).2
  have hc : cen S.L b.scale x = crd S 0 (center S c) := by
    rw [← hs]
    exact (Finset.mem_filter.mp ((mem_centerBlock S c x).mpr hcell)).2
  obtain ⟨t, ht, hcen, hxt⟩ : ∃ t : Fin 4 → ℤ, (t = 0 ∨ t = rowStep S b) ∧
      crd S 0 (center S c) = ofs (initialFine S b) t ∧
      x ∈ Blk S.toDomSeq b.scale (ofs (initialFine S b) t) := by
    rcases Finset.mem_union.mp hx with h0 | h1
    · have h0' : cen S.L b.scale x = initialFine S b := (Finset.mem_filter.mp h0).2
      exact ⟨0, Or.inl rfl, by simpa only [ofs_zero] using hc.symm.trans h0',
        by simpa only [ofs_zero] using h0⟩
    · have h1' : cen S.L b.scale x = ynext S b.scale (initialFine S b) b.1.2.2 :=
        (Finset.mem_filter.mp h1).2
      rw [terminal_eq_ofs S b] at h1'
      exact ⟨rowStep S b, Or.inr rfl, hc.symm.trans h1', terminal_eq_ofs S b ▸ h1⟩
  obtain ⟨w, hw, hx₀⟩ := cell_offset S hxt
  have hxb : x = ofs (initialFine S b) (t + w) := hx₀.trans (ofs_ofs _ _ _)
  obtain ⟨r, hr, hrc⟩ := source_initial_offset S c
  rw [hs] at hr
  have hcb : initialFine S c = ofs (initialFine S b) (t + r) := by
    rw [hrc, hcen, ofs_ofs]
  have hstart := rowBox_of_offset S b t w ht hw
  have hend : LatticePaths.InBox (rowBoxLo S b) (rowBoxHi S b) (t + r) := by
    intro κ
    have hv := hr κ
    rcases ht with rfl | rfl <;> by_cases hκ : κ = b.1.2.2 <;>
      simp only [rowBoxLo, rowBoxHi, rowStep, Pi.add_apply, Pi.zero_apply, Pi.single_apply,
        hκ, ite_true, ite_false, sub_zero] at hv ⊢ <;> omega
  have hh : (2 : ℤ) * (half S.L b.scale : ℤ) + 1 = ((S.L ^ b.scale : ℕ) : ℤ) := by
    exact_mod_cast two_half_add_one S.L_odd b.scale
  have hsize : (6 : ℤ) * ((S.L ^ b.scale : ℕ) : ℤ) ≤ (SequenceAverages.N0 S : ℤ) := by
    exact_mod_cast CoreLean.SFBounds.six_pow_le_NF S (j := b.scale) b.property.1
  have hdisp (κ : Fin 4) : displacement S c x κ = r κ - w κ := by
    have hcast : initialFine S c κ - x κ = ((r κ - w κ : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      rw [hcb, hxb]
      simp only [ofs, Pi.add_apply, Int.cast_add, Int.cast_sub]
      abel
    change (initialFine S c κ - x κ).valMinAbs = r κ - w κ
    rw [hcast]
    have hv := hr κ
    have hcoord := hw κ
    exact Blocks.valMinAbs_intCast (by omega) (by omega)
  have hvbox (v : Fin 4 → ℤ) (hv : Partial 0 (displacement S c x) [3, 2, 1, 0] v) :
      ofs x v ∈ rowBox S b := by
    refine ⟨t + w + v, ?_, by rw [hxb, ofs_ofs]⟩
    intro κ
    have h₀ := hstart κ
    have h₁ := hend κ
    by_cases hx' : κ ∈ ([3, 2, 1, 0] : List (Fin 4))
    · have hp := (hv κ).2 hx'
      simp only [LatticePaths.Btw, Pi.zero_apply, sub_zero, hdisp] at hp
      simp only [Pi.add_apply] at h₀ h₁ ⊢
      omega
    · have hp := (hv κ).1 hx'
      simpa only [Pi.add_apply, hp, Pi.zero_apply, add_zero] using h₀
  obtain ⟨p, q, hp, hq, hsite, hplus⟩ :=
    mem_stair x (displacement S c x) _ 0 (by decide) d hd
  exact ⟨hsite ▸ hvbox p hp, hplus ▸ hvbox q hq⟩

private noncomputable def rowBoxOrigin (b : LBond S) : Fine :=
  ofs (initialFine S b) (rowBoxLo S b)

private def rowBoxWidth (b : LBond S) (i : Fin 4) : ℕ :=
  (rowBoxHi S b i - rowBoxLo S b i + 1).toNat

private lemma rowBoxWidth_le (b : LBond S) (i : Fin 4) : rowBoxWidth S b i ≤ 4 * S.L ^ b.scale := by
  have hh : (2 : ℤ) * (half S.L b.scale : ℤ) + 1 = ((S.L ^ b.scale : ℕ) : ℤ) := by
    exact_mod_cast two_half_add_one S.L_odd b.scale
  by_cases hi : i = b.1.2.2 <;>
    simp only [rowBoxWidth, rowBoxLo, rowBoxHi, hi, ite_true, ite_false, sub_zero] <;> omega

private lemma rowBox_pt (b : LBond S) (m : Fin 4 → ℕ) :
    pt (rowBoxOrigin S b) m =
      ofs (initialFine S b) (rowBoxLo S b + fun i => (m i : ℤ)) := by
  funext i
  simp only [pt, rowBoxOrigin, ofs, Pi.add_apply, Int.cast_add, Int.cast_natCast, add_assoc]

private lemma mem_rowBox_iff (b : LBond S) (x : Fine) : x ∈ rowBox S b ↔
    ∃ m : Fin 4 → ℕ, CoreLean.InBox (rowBoxWidth S b) m ∧ x = pt (rowBoxOrigin S b) m := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    let m (i : Fin 4) : ℕ := (w i - rowBoxLo S b i).toNat
    refine ⟨m, ?_, ?_⟩
    · intro i
      have hi := hw i
      change (w i - rowBoxLo S b i).toNat < (rowBoxHi S b i - rowBoxLo S b i + 1).toNat
      omega
    · rw [rowBox_pt]
      congr 1
      funext i
      have hi := hw i
      change w i = rowBoxLo S b i + ((w i - rowBoxLo S b i).toNat : ℤ)
      omega
  · rintro ⟨m, hm, rfl⟩
    refine ⟨rowBoxLo S b + fun i => (m i : ℤ), ?_, rowBox_pt S b m⟩
    intro i
    have hi := hm i
    change m i < (rowBoxHi S b i - rowBoxLo S b i + 1).toNat at hi
    change rowBoxLo S b i ≤ rowBoxLo S b i + (m i : ℤ) ∧
      rowBoxLo S b i + (m i : ℤ) ≤ rowBoxHi S b i
    omega

private lemma rowBox_bondCoords (b : LBond S) (i : Fin 4) {x : Fine} (hx : x ∈ rowBox S b)
    (hx' : x + unit _ i ∈ rowBox S b) :
    ∃ m : Fin 4 → ℕ, CoreLean.InBox (rowBoxWidth S b) m ∧
      m i + 1 < rowBoxWidth S b i ∧ x = pt (rowBoxOrigin S b) m := by
  obtain ⟨m, hm, he⟩ := (mem_rowBox_iff S b x).mp hx
  obtain ⟨m', hm', he'⟩ := (mem_rowBox_iff S b (x + unit _ i)).mp hx'
  refine ⟨m, hm, ?_, he⟩
  rw [he, pt_add_unit] at he'
  have hei := congrFun he' i
  simp only [pt, Function.update_self, add_right_inj] at hei
  rw [ZMod.natCast_eq_natCast_iff'] at hei
  have hN := CoreLean.SFBounds.six_pow_le_NF S (j := b.scale) b.property.1
  have hpos := pow_pos S.Lpos b.scale
  have hwi := rowBoxWidth_le S b i
  have hmi := hm i
  have hm'i := hm' i
  rw [Nat.mod_eq_of_lt (show m i + 1 < SequenceAverages.N0 S by omega),
    Nat.mod_eq_of_lt (show m' i < SequenceAverages.N0 S by omega)] at hei
  omega

private lemma rowBoxData {G : GaugeGroup N}
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (b : LBond S) {α : ℝ} (hP : PlaqBoundHS U (rowBox S b) α) :
    BoxData U (rowBoxOrigin S b) (rowBoxWidth S b) α := by
  refine ⟨fun _ _ _ _ => G.unitary _ (hU _ _), ?_⟩
  intro m i j hij hm hi hj
  have hmBox (m' : Fin 4 → ℕ) (hm' : CoreLean.InBox (rowBoxWidth S b) m') :
      pt (rowBoxOrigin S b) m' ∈ rowBox S b :=
    (mem_rowBox_iff S b _).mpr ⟨m', hm', rfl⟩
  have hnext {m' : Fin 4 → ℕ} (hm' : CoreLean.InBox (rowBoxWidth S b) m')
      {ν : Fin 4} (hν : m' ν + 1 < rowBoxWidth S b ν) :
      CoreLean.InBox (rowBoxWidth S b) (Function.update m' ν (m' ν + 1)) := by
    intro κ
    by_cases hk : κ = ν
    · subst κ
      simpa only [Function.update_self] using hν
    · rw [Function.update_of_ne hk]
      exact hm' κ
  have hi' := hnext hm hi
  have hj' := hnext hm hj
  have hij' : (Function.update m i (m i + 1)) j + 1 < rowBoxWidth S b j := by
    rw [Function.update_of_ne (ne_of_gt hij)]
    exact hj
  apply hP i j (pt (rowBoxOrigin S b) m)
  refine ⟨hmBox m hm, ?_, ?_, ?_⟩
  · rw [pt_add_unit]
    exact hmBox _ hi'
  · rw [pt_add_unit]
    exact hmBox _ hj'
  · rw [pt_add_unit, pt_add_unit]
    exact hmBox _ (hnext hi' hij')

lemma treeGauge_mem {G : GaugeGroup N} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) (x₀ x : Fine) : treeGauge U x₀ x ∈ G.carrier := by
  have hl (w : Fin 4 → ℕ) (i : Fin 4) : ∀ k, lineProd U x₀ w i k ∈ G.carrier := by
    intro k
    induction k with
    | zero => rw [lineProd_zero]; exact G.carrier.one_mem
    | succ k ih => rw [lineProd_succ]; exact G.carrier.mul_mem ih (hU _ _)
  unfold treeGauge treeHol
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (hl _ _ _) (hl _ _ _))
    (hl _ _ _)) (hl _ _ _)

open scoped Matrix.Norms.L2Operator in
/-- The plaquette bound supplies a gauge with small logarithms on all bonds
in the row box. The bound applies to both orientations. -/
theorem rowBox_gauge_logs_on_box {G : GaugeGroup N}
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1 / 4)
    (b : LBond S) (hb : 0 < b.scale)
    (hP : PlaqBoundHS U (rowBox S b)
      (εp * (SequenceAverages.a0 S / sp S.L S.k (b.scale - 1)) ^ 2)) :
    ∃ u : Fine → GLN, (∀ x, u x ∈ G.carrier) ∧
      ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ rowBox S b → d.plus ∈ rowBox S b →
        ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
          ‖X‖ ≤ 19 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp * ((S.L : ℝ) ^ b.scale)⁻¹ := by
  let u := treeGauge U (rowBoxOrigin S b)
  refine ⟨u, fun x => treeGauge_mem S U hU _ x, ?_⟩
  let r := (S.L : ℝ) ^ b.scale
  let α := (S.L : ℝ) ^ 2 * εp * r⁻¹ ^ 2
  let δ := 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp * r⁻¹
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hr : 0 < r := pow_pos (by linarith) _
  have hp : 0 < sp S.L S.k (b.scale - 1) := SeqDom.sp_pos S.Lpos _
  have hstep : r * SequenceAverages.a0 S = S.L * sp S.L S.k (b.scale - 1) := by
    change sp S.L S.k b.scale = S.L * sp S.L S.k (b.scale - 1)
    rw [← SeqDom.sp_succ, Nat.sub_add_cancel hb]
  have hpl : PlaqBoundHS U (rowBox S b) α := by
    have heq : SequenceAverages.a0 S / sp S.L S.k (b.scale - 1) = S.L * r⁻¹ := by
      field_simp
      nlinarith only [hstep]
    rw [heq] at hP
    have he : εp * ((S.L : ℝ) * r⁻¹) ^ 2 = α := by dsimp [α]; ring
    rwa [he] at hP
  have hwidth (i : Fin 4) : rowBoxWidth S b i ≤ SequenceAverages.N0 S :=
    (rowBoxWidth_le S b i).trans ((by omega : 4 * S.L ^ b.scale ≤ 6 * S.L ^ b.scale).trans
      (CoreLean.SFBounds.six_pow_le_NF S (j := b.scale) b.property.1))
  have hδ : δ ≤ 1 / 4 := by
    refine (mul_le_of_le_one_right (by positivity) ?_).trans hsmall
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hpos (i : Fin 4) (x : Fine) (hx : x ∈ rowBox S b) (hx' : x + unit _ i ∈ rowBox S b) :
      ∃ X : Mat, (U.gauge u) i x = expU (Complex.I • X) ∧
        ‖X‖ ≤ 19 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp * r⁻¹ := by
    obtain ⟨m, hm, hi, rfl⟩ := rowBox_bondCoords S b i hx hx'
    let W := (U.gauge u) i (pt (rowBoxOrigin S b) m)
    have hw : ‖(W : Mat) - 1‖ ≤ δ := by
      have h := (cube_gauge (rowBoxWidth_le S b) hwidth (by dsimp [α]; positivity)
        (rowBoxData S U hU b hpl) hm hi).2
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
    · have hc : ‖LogM (W : Mat)‖ ≤ ‖(W : Mat) - 1‖ / (1 - ‖(W : Mat) - 1‖) :=
        BakerCampbellHausdorff.norm_log1p_le_div (𝕂 := ℂ) hw'
      change ‖-Complex.I • LogM (W : Mat)‖ ≤ _
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine hc.trans ?_
      calc
        _ ≤ ‖(W : Mat) - 1‖ / (3 / 4) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith [hw.trans hδ])
        _ ≤ δ / (3 / 4) := div_le_div_of_nonneg_right hw (by norm_num)
        _ ≤ _ := by
          dsimp [δ]
          nlinarith only [show 0 ≤ Real.sqrt N * (S.L : ℝ) ^ 2 * εp * r⁻¹ by positivity]
  intro d h₀ h₁
  rcases d with ⟨x, i, p⟩
  cases p
  · change x - unit _ i ∈ rowBox S b at h₁
    obtain ⟨X, hX, hXn⟩ := hpos i (x - unit _ i) h₁ (by simpa only [sub_add_cancel] using h₀)
    refine ⟨-X, ?_, by simpa only [norm_neg] using hXn⟩
    change ((U.gauge u) i (x - unit _ i))⁻¹ = _
    rw [hX, expU_inv, smul_neg]
  · exact hpos i x h₀ h₁

open scoped Matrix.Norms.L2Operator in
/-- Restrict the sequence plaquette estimate to the row box. -/
theorem rowBox_gauge_logs {G : GaugeGroup N} (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1 / 4)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
      (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2))
    (b : LBond S) (hb : 0 < b.scale) :
    ∃ u : Fine → GLN, (∀ x, u x ∈ G.carrier) ∧
      ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ rowBox S b → d.plus ∈ rowBox S b →
        ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
          ‖X‖ ≤ 19 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp * ((S.L : ℝ) ^ b.scale)⁻¹ :=
  rowBox_gauge_logs_on_box S U hU hε hsmall b hb fun i j x hx =>
    hP _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨rowBox_mem_prev S hRM b hx.1, rowBox_mem_prev S hRM b hx.2.1,
        rowBox_mem_prev S hRM b hx.2.2.1, rowBox_mem_prev S hRM b hx.2.2.2⟩

/-- The actual average maps real Lie algebra fields to real layer data under
the scaled plaquette hypothesis. -/
theorem Qseq_mem_lie_of_plaquettes_uniform_on_active [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      ∀ D : Set (Site (SequenceAverages.N0 S)),
      (∀ b : LBond S, 0 < b.scale → rowBox S b ⊆ D) →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j ∩ D)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b : LBond S,
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  classical
  obtain ⟨d, hd, hreal⟩ := Qseq_mem_lie_of_box_logs_uniform_active G hGc hG L hL₀
  let K := 19 * Real.sqrt N * (L : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min d (1 / 32) / (K + 1), div_pos (lt_min hd (by norm_num)) (by positivity), ?_⟩
  intro S hSL hRM hn U hU εp hεp hεδ D hD hP A hA b
  subst L
  by_cases hb : b.scale = 0
  · rw [Qseq_scale_zero _ _ _ _ _ _ hb]
    exact hA _ _
  have ht : εp * (K + 1) ≤ min d (1 / 32) := (le_div_iff₀ (by positivity)).mp hεδ
  have hKε : K * εp ≤ min d (1 / 32) := by linarith
  have hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1 / 4 := by
    have h := hKε.trans (min_le_right d (1 / 32))
    dsimp [K] at h
    nlinarith only [h, show 0 ≤ Real.sqrt N * (S.L : ℝ) ^ 2 * εp by positivity]
  have hbpos := Nat.pos_of_ne_zero hb
  have hbox (x : Site (SequenceAverages.N0 S)) (hx : x ∈ rowBox S b) :
      x ∈ (S.toDomSeq).Ω (b.scale - 1) ∩ D := ⟨rowBox_mem_prev S hRM b hx, hD b hbpos hx⟩
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box S U hU hεp hsmall b hbpos fun i j x hx =>
    hP _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨hbox _ hx.1, hbox _ hx.2.1, hbox _ hx.2.2.1, hbox _ hx.2.2.2⟩
  refine hreal S rfl hn U hU b u hu (mul_nonneg hK hεp) (hKε.trans (min_le_left _ _)) ?_ A hA
  intro e he
  obtain ⟨_, h₀, h₁⟩ := Finset.mem_filter.mp he
  exact hlogs ⟨e.1, e.2, true⟩ (Xc_subset_rowBox S b h₀) (Xc_subset_rowBox S b h₁)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qseq_mem_lie_of_plaquettes_uniform_on [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      ∀ D : Set (Site (SequenceAverages.N0 S)),
      (∀ b : LBond S, 0 < b.scale → rowBox S b ⊆ D) →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j ∩ D)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b : LBond S,
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  obtain ⟨δ, hδ, hbound⟩ := Qseq_mem_lie_of_plaquettes_uniform_on_active G hGc hG L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hRM hn
  exact hbound S hSL hRM (fun l _ => hn l)

/-- The vector average is real when the plaquette bounds hold on the
whole sequence of domains. -/
theorem Qseq_mem_lie_of_plaquettes_uniform_active [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b : LBond S,
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  obtain ⟨δ, hδ, h⟩ := Qseq_mem_lie_of_plaquettes_uniform_on_active G hGc hG L hL₀
  exact ⟨δ, hδ, fun S hSL hRM hn U hU εp hε hs hP =>
    h S hSL hRM hn U hU hε hs Set.univ (fun _ _ _ _ => Set.mem_univ _)
      (by simpa only [Set.inter_univ] using hP)⟩

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qseq_mem_lie_of_plaquettes_uniform [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b : LBond S,
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  obtain ⟨δ, hδ, hbound⟩ := Qseq_mem_lie_of_plaquettes_uniform_active G hGc hG L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hRM hn
  exact hbound S hSL hRM (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem Qseq_mem_lie_of_plaquettes [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b : LBond S,
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  obtain ⟨δ, hδ, h⟩ := Qseq_mem_lie_of_plaquettes_uniform G hGc hG S.L S.three_le_L
  exact ⟨δ, hδ, h S rfl⟩

open scoped Matrix.Norms.L2Operator in
/-- The positive-scale same-scale entry bound from the plaquette hypothesis,
with a smallness threshold depending on the lattice ratio and gauge group. -/
theorem sameScaleEntry_bound_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ b : LBond S, 0 < b.scale → PlaqBoundHS U (rowBox S b)
        (εp * (SequenceAverages.a0 S / sp S.L S.k (b.scale - 1)) ^ 2)) →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale → ∀ Z : Mat,
        ‖sameScaleEntry S U b c Z‖ ≤
          (19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp) * ‖Z‖ := by
  classical
  obtain ⟨r, C3, hr, hC3, hentry⟩ := sameScaleEntry_bound_of_gauge_logs_uniform_active G hGc hN L hL₀
  let K := 19 * Real.sqrt N * (L : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ := min r (1 / 32) / (K + 1)
  refine ⟨δ, C3, div_pos (lt_min hr (by norm_num)) (by positivity), hC3, ?_⟩
  intro S hSL hn U hU εp hεp hεδ hP b c hb hs Z
  subst L
  have ht : εp * (K + 1) ≤ min r (1 / 32) := (le_div_iff₀ (by positivity)).mp hεδ
  have hKε : K * εp ≤ min r (1 / 32) := by linarith
  have hsmall : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1 / 4 := by
    have h := hKε.trans (min_le_right r (1 / 32))
    dsimp [K] at h
    nlinarith only [h, show 0 ≤ Real.sqrt N * (S.L : ℝ) ^ 2 * εp by positivity]
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box S U hU hεp hsmall b hb (hP b hb)
  have hbox (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ Bq S b.scale (initialFine S b) b.1.2.2) :=
    Finset.mem_filter.mp he
  have H := hentry S rfl hn U hU b c hb hs u hu (mul_nonneg hK hεp)
    (hKε.trans (min_le_left _ _)) (by
      intro e he
      obtain ⟨X, hX, hnorm⟩ := hlogs ⟨e.1, e.2, true⟩
        (Xc_subset_rowBox S b (hbox e he).2.1) (Xc_subset_rowBox S b (hbox e he).2.2)
      exact ⟨X, hX, hnorm⟩) (by
      intro e he hφ d hd
      obtain ⟨hsite, hplus⟩ := transportPath_in_rowBox S b c hs (hbox e he).2.1 hφ hd
      obtain ⟨X, hX, hnorm⟩ := hlogs d hsite hplus
      exact ⟨X, hX, by simpa only [hs] using hnorm⟩) Z
  refine H.trans (le_of_eq ?_)
  dsimp [K]
  ring

open scoped Matrix.Norms.L2Operator in
/-- The torus estimate follows by restricting the plaquette bound to each row box. -/
theorem sameScaleEntry_bound_of_plaquettes_uniform_active (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale → ∀ Z : Mat,
        ‖sameScaleEntry S U b c Z‖ ≤
          (19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp) * ‖Z‖ := by
  obtain ⟨δ, C3, hδ, hC3, hEntry⟩ := sameScaleEntry_bound_of_row_plaquettes G hGc hN L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hRM hn U hU εp hεp hεδ hP
  exact hEntry S hSL hn U hU hεp hεδ fun b _ i j x hx =>
    hP _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨rowBox_mem_prev S hRM b hx.1, rowBox_mem_prev S hRM b hx.2.1,
        rowBox_mem_prev S hRM b hx.2.2.1, rowBox_mem_prev S hRM b hx.2.2.2⟩

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem sameScaleEntry_bound_of_plaquettes_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale → ∀ Z : Mat,
        ‖sameScaleEntry S U b c Z‖ ≤
          (19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp) * ‖Z‖ := by
  obtain ⟨δ, C3, hδ, hC3, hbound⟩ := sameScaleEntry_bound_of_plaquettes_uniform_active G hGc hN L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hRM hn
  exact hbound S hSL hRM (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem sameScaleEntry_bound_of_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale → ∀ Z : Mat,
        ‖sameScaleEntry S U b c Z‖ ≤
          (19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp) * ‖Z‖ := by
  obtain ⟨δ, C3, hδ, hC3, h⟩ := sameScaleEntry_bound_of_plaquettes_uniform G hGc hN S.L S.three_le_L
  exact ⟨δ, C3, hδ, hC3, h S rfl⟩

/-- The weighted `E₀` estimate of the function-field identity for an actual
gauge field with the scale-dependent plaquette hypothesis. -/
theorem sameScaleError_weighted_of_plaquettes_uniform [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ ν : LBond S → Mat,
        Real.sqrt (∑ b, b.ac ^ 2 * hs2 (sameScaleError S U ν b)) ≤
          (304 * N * 1280 * (C3 + 192) * (S.L : ℝ) ^ 2 * εp) *
            Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  obtain ⟨δ, C3, hδ, hC3, hentry⟩ := sameScaleEntry_bound_of_plaquettes_uniform G hGc (NeZero.pos N) L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hRM hn U hU εp hεp hεδ hP ν
  exact sameScaleError_weighted_bound S (by omega) hn U hC3 hεp
    (hentry S hSL hRM hn U hU hεp hεδ hP) ν

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem sameScaleError_weighted_of_plaquettes [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ ν : LBond S → Mat,
        Real.sqrt (∑ b, b.ac ^ 2 * hs2 (sameScaleError S U ν b)) ≤
          (304 * N * 1280 * (C3 + 192) * (S.L : ℝ) ^ 2 * εp) *
            Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  obtain ⟨δ, C3, hδ, hC3, h⟩ := sameScaleError_weighted_of_plaquettes_uniform G hGc S.L S.three_le_L
  exact ⟨δ, C3, hδ, hC3, h S rfl⟩

open RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- The local averaging kernel bound follows from the same plaquette
hypothesis used for the same-scale perturbation. -/
theorem Qat_norm_le_of_row_plaquettes [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ b : LBond S, 0 < b.scale → PlaqBoundHS U (rowBox S b)
        (εp * (SequenceAverages.a0 S / sp S.L S.k (b.scale - 1)) ^ 2)) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
        ‖Qat S U A q‖ ≤ 3 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖ := by
  classical
  obtain ⟨δ₁, C, hδ₁, hC, hdiff⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL₀
  obtain ⟨δ₂, hδ₂, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL₀
  let K := 19 * Real.sqrt N * (L : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let d := min (min δ₁ δ₂) (min (1 / 32) (1 / (C + 1)))
  have hd : 0 < d := lt_min (lt_min hδ₁ hδ₂) (lt_min (by norm_num) (by positivity))
  refine ⟨d / (K + 1), div_pos hd (by positivity), ?_⟩
  intro S hSL hn U hU εp hεp hsmall hP A q hq
  subst L
  rcases q with ⟨j, y, i⟩
  let b := toLB S (j, y, i) hq
  have hi : initialFine S b = y := crd_zero_emb S _
  have hrow : rowIndex S b = (j, y, i) := by
    change (j, initialFine S b, i) = _
    rw [hi]
  have hrow' : b.scale = j := rfl
  have hdir : b.1.2.2 = i := rfl
  have hb : 0 ≤ K * εp := mul_nonneg hK hεp
  have hεd : K * εp ≤ d := by
    have hs := (le_div_iff₀ (by positivity : 0 < K + 1)).mp hsmall
    linarith
  by_cases hj : j = 0
  · have he (V : Config N (SequenceAverages.N0 S)) :
        Qat S V A (j, y, i) = A i y := by
      rw [← hrow, ← qseq_rowIndex, Qseq_scale_zero _ _ _ _ _ _ (hrow'.trans hj)]
      exact congrArg (A i) hi
    rw [he U, ← he oneC]
    exact (Qat_one_le_active S A hq hn).trans (by gcongr; norm_num)
  have hδ : K * εp ≤ min (1 / 32) (1 / (C + 1)) := hεd.trans (min_le_right _ _)
  have hsmall' : 12 * Real.sqrt N * (S.L : ℝ) ^ 2 * εp ≤ 1 / 4 := by
    have h := hδ.trans (min_le_left (1 / 32) (1 / (C + 1)))
    dsimp [K] at h
    nlinarith only [h, show 0 ≤ Real.sqrt N * (S.L : ℝ) ^ 2 * εp by positivity]
  have hCε : C * (K * εp) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (hδ.trans (min_le_right _ _))
    nlinarith only [h, hb]
  have hbpos : 0 < b.scale := hrow'.symm ▸ Nat.pos_of_ne_zero hj
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box S U hU hεp hsmall' b hbpos (hP b hbpos)
  have hlog (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ Bq S b.scale (initialFine S b) b.1.2.2) :
      ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
        ‖X‖ ≤ K * εp * ((S.L : ℝ) ^ b.scale)⁻¹ := by
    have he' := (Finset.mem_filter.mp he).2
    exact hlogs ⟨e.1, e.2, true⟩ (Xc_subset_rowBox S b he'.1) (Xc_subset_rowBox S b he'.2)
  have hunit (x : Site (SequenceAverages.N0 S)) (Z : Mat) : ‖Ad (u x) Z‖ = ‖Z‖ :=
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x)) Z
  have ha : ‖Qat S U A (j, y, i)‖ = ‖Qat S (U.gauge u) (AdF1 u A) (j, y, i)‖ := by
    rw [← hrow, ← qseq_rowIndex, ← qseq_rowIndex]
    rw [hcov S rfl hn U b u hu hb (hεd.trans ((min_le_left _ _).trans (min_le_right _ _))) hlog A,
      hunit]
  let w := (((S.L : ℝ) ^ j) ^ 4)⁻¹
  let s := ∑ e ∈ Bq S j y i, ‖A e.2 e.1‖
  have hsum : ∑ e ∈ Bq S j y i, ‖AdF1 u A e.2 e.1‖ = s :=
    Finset.sum_congr rfl fun e _ => hunit e.1 (A e.2 e.1)
  have hlog' : ∀ e ∈ Bq S j y i, ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
      ‖X‖ ≤ K * εp * ((S.L : ℝ) ^ j)⁻¹ := by
    simpa only [hrow', hi, hdir] using hlog
  have hD := hdiff S rfl hn hq (U.gauge u) hb
    (hεd.trans ((min_le_left _ _).trans (min_le_left _ _))) hlog' (AdF1 u A)
  have hF := Qat_one_le_active S (AdF1 u A) hq hn
  rw [hsum] at hD hF
  change ‖Qat S U A (j, y, i)‖ ≤ 3 * w * s
  rw [ha]
  let x := Qat S (U.gauge u) (AdF1 u A) (j, y, i)
  let z := Qat S oneC (AdF1 u A) (j, y, i)
  have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - z) z
  refine htri.trans ((add_le_add hD hF).trans ?_)
  have hs : 0 ≤ w * s := by dsimp [w, s]; positivity
  have he := mul_le_mul_of_nonneg_right hCε hs
  change C * (K * εp) * w * s + 2 * w * s ≤ 3 * w * s
  nlinarith only [he]

open RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- The torus estimate follows by restricting the plaquette bound to each row box. -/
theorem Qat_norm_le_of_plaquettes_uniform_active [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
        ‖Qat S U A q‖ ≤ 3 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖ := by
  obtain ⟨δ, hδ, hEntry⟩ := Qat_norm_le_of_row_plaquettes G hGc L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hRM hn U hU εp hεp hεδ hP
  exact hEntry S hSL hn U hU hεp hεδ fun b _ i j x hx =>
    hP _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨rowBox_mem_prev S hRM b hx.1, rowBox_mem_prev S hRM b hx.2.1,
        rowBox_mem_prev S hRM b hx.2.2.1, rowBox_mem_prev S hRM b hx.2.2.2⟩

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qat_norm_le_of_plaquettes_uniform [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
        ‖Qat S U A q‖ ≤ 3 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖ := by
  obtain ⟨δ, hδ, hbound⟩ := Qat_norm_le_of_plaquettes_uniform_active G hGc L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hRM hn
  exact hbound S hSL hRM (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem Qat_norm_le_of_plaquettes [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
      (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Fine × Fin 4), q ∈ QB S →
        ‖Qat S U A q‖ ≤ 3 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖ := by
  obtain ⟨δ, hδ, h⟩ := Qat_norm_le_of_plaquettes_uniform G hGc S.L S.three_le_L
  exact ⟨δ, hδ, h S rfl⟩

end LayerBump
end BlockFormDirichlet
end CoreLean
