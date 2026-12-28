module

public import CoreLean.RAF2
public import CoreLean.UnitFormTerms
public import CoreLean.RetainedUnitCircCone
public import CoreLean.UnitObjectsProof

@[expose] public section

/-! # `lem:unit-form-walks`, (UF4b): locality

* `Vq_local_blocks`: the average `Mⁿ(U)` at a bond of `T^{(n)}` reads `U` on its two blocks only: its cone lies in its
  region (`coneB_of_region`), whose sites lie in the two blocks (`img_mem_of_blocks`), and the averages are local
  in their cones (`SFLocality.Mpow_local`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ}

/-- **`Mⁿ(U)` at a bond reads `U` on the two blocks of the bond.** -/
theorem Vq_local_blocks (S : SeqDom) {n : ℕ} (hn : n ≤ S.k)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) {Q : Set (Site (SequenceAverages.N0 S))}
    {U U' : Config N (SequenceAverages.N0 S)} (hUU : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = U' κ x)
    {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)} (hy : blockN S n y ⊆ Q) (hy' : blockN S n (y + unit _ μ) ⊆ Q) :
    RetainedUnit.Vq (hS S) S.mT S.k U n μ y = RetainedUnit.Vq (hS S) S.mT S.k U' n μ y := by
  unfold RetainedUnit.Vq
  apply SFLocality.Mpow_local hlev U U' n μ y
  have hc := coneB_of_region (hS S) S.mT S.k n hn hlev μ (cOf (hS S) S.mT S.k y)
    (fun κ z => U κ z = U' κ z) fun κ x' _ h1 h2 => by
      refine hUU κ _ (img_mem_of_blocks S hn hy hy' h1) ?_
      rw [← img_add_single S y x' κ]
      exact img_mem_of_blocks S hn hy hy' h2
  rwa [baseOf_top] at hc

variable [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Q̃` at `c` reads its argument on the bonds of `B¹(c)` only**: `unitLog` does (`unitLog_restrict`), and the
derivative at `0` of `f = f ∘ restrictC` is `Df(0) ∘ restrictC` (chain rule; both vanish if `f` is not differentiable
at `0`). -/
lemma Qt_restrictC' {n : ℕ} [NeZero n] {h : ℕ} (hroom : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4)
    (B : Form1 N n) : RetainedUnit.Qt V y μ h B = RetainedUnit.Qt V y μ h (restrictC y h μ B) := by
  set f : Form1 N n → Mat := fun B => unitLog V B y μ h with hf
  have hfR : f = f ∘ restrictCL y h μ := funext fun B => by
    simp only [hf, Function.comp_apply, restrictCL_apply]
    exact unitLog_restrict hroom y μ V B
  have key : fderiv ℂ f 0 B = fderiv ℂ f 0 (restrictC y h μ B) := by
    by_cases hd : DifferentiableAt ℂ f 0
    · have hd' : DifferentiableAt ℂ f (restrictCL y h μ 0) := by rwa [map_zero]
      conv_lhs => rw [hfR, fderiv_comp (0 : Form1 N n) hd' (restrictCL y h μ).differentiableAt]
      rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, map_zero, restrictCL_apply]
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  show RelativeAverage.Qpl V y μ h B = RelativeAverage.Qpl V y μ h (restrictC y h μ B)
  unfold RelativeAverage.Qpl
  simp only [ContinuousLinearMap.smul_apply]
  congr 1

open scoped Classical in
/-- **`C` at a bond `b` reads `V` on the blocks `B¹(c')` of the coarse bonds `c'` with central bond `b`** (`qc_local`,
`Qt_local`). -/
lemma CmapV_bond_congr {S : SeqDom} {n : ℕ} (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    {V V' : Config N (nn (hS S) S.mT S.k n)} (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (hVV : ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = b → ∀ ν z,
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z → V ν z = V' ν z)
    (X : Form1 N (nn (hS S) S.mT S.k n)) : CmapV S n V X b.1 b.2 = CmapV S n V' X b.1 b.2 := by
  set D := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n X) with hD
  set D' := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n X) with hD'
  have key : hmapV S n V D b.1 b.2 = hmapV S n V' D' b.1 b.2 := by
    unfold hmapV
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    rw [deltaB_apply, deltaB_apply]
    by_cases he : b.1 = (cb (hS S) S.mT S.k n c').1 ∧ b.2 = (cb (hS S) S.mT S.k n c').2
    · rw [if_pos he, if_pos he]
      have hb : cb (hS S) S.mT S.k n c' = b := (Prod.ext he.1 he.2).symm
      have hc'O := (Finset.mem_filter.1 hc').2
      rw [hD, hD']
      dsimp only
      rw [qc_local hroom (hVV c' hc'O hb), Qt_local hroom (hVV c' hc'O hb)]
    · rw [if_neg he, if_neg he]
  show (restrictStarV S n X - hmapV S n V D) b.1 b.2 = (restrictStarV S n X - hmapV S n V' D') b.1 b.2
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, key]

omit [NeZero N] in
/-- **A box `Δ'` (at the level `n`) meeting the support of `h_□` at a site of the scale `≥ n - 1` lies in `□̃⁴`**, for
every cube `□ ∈ 𝒟`, if `L³ ≤ M`: the index `j` of `□` is at least `n - 2` (`scale_of_enl0`), so `a_n ≤ L²a_j`; the box
has the diameter at most `(6h + 3)a_n = 3La_n ≤ 3L³a_j ≤ 3Ma_j`, and the site is within `⅔Ma_j` of the centre, so the
box lies within `(3 + ⅔)Ma_j ≤ 5Ma_j` of the centre. -/
lemma box_sub_enl4 (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR2 : 2 * S.L ≤ S.R) (hML : S.L ^ 3 ≤ S.L ^ S.mM)
    (y : Site (nn (hS S) S.mT S.k n)) {x : Site (SequenceAverages.N0 S)} {z₁ : Site (nn (hS S) S.mT S.k n)}
    (hz₁ : z₁ ∈ DeltaP y (hS S)) (hx1 : x ∈ blockN S n z₁) (hxq : hWDir S hM hR hD q x ≠ 0)
    (hsc : n ≤ S.toDomSeq.sc x + 1) :
    (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ enl q 4 := by
  intro w hw
  simp only [Set.mem_iUnion] at hw
  obtain ⟨z₂, hz₂, hw2⟩ := hw
  have hd := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hxq)
  have hx0 : x ∈ enl q 0 := by
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1
    have : 0 ≤ sM S q.1 := mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos (k := S.k) S.Lpos _).le
    push_cast; linarith
  have hj := (scale_of_enl0 hD hq hR2 hx0).2
  have hnj : n ≤ (q.1 : ℕ) + 2 := by omega
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos (q.1 : ℕ)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have han : sp S.L S.k n ≤ (S.L : ℝ) ^ 2 * sp S.L S.k (q.1 : ℕ) := by
    unfold sp
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by unfold eta; positivity)
  have hz12 : Blocks.dinf z₂ z₁ ≤ 6 * hS S + 2 := by
    have h1 : Blocks.dinf z₂ y ≤ 3 * hS S + 1 := hz₂
    have h2 : Blocks.dinf z₁ y ≤ 3 * hS S + 1 := hz₁
    have := Blocks.dinf_triangle z₂ y z₁
    rw [Blocks.dinf_comm y z₁] at this
    omega
  have hlp : dist (levelPoint S n z₂) (levelPoint S n z₁) ≤ ((6 * hS S + 2 : ℕ) : ℝ) * sp S.L S.k n := by
    rw [dist_levelPoint S hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz12) hspn.le
  push_cast at hlp
  have hw' : dist (S.ef w) (levelPoint S n z₂) ≤ sp S.L S.k n / 2 := hw2
  have hx' : dist (S.ef x) (levelPoint S n z₁) ≤ sp S.L S.k n / 2 := hx1
  have hLh : (S.L : ℝ) = 2 * hS S + 1 := by exact_mod_cast L_eq S
  have hML' : (S.L : ℝ) ^ 3 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hML
  have hbox : (6 * (hS S : ℝ) + 3) * sp S.L S.k n ≤ 3 * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (q.1 : ℕ)) := by
    have e : (6 * (hS S : ℝ) + 3) = 3 * (S.L : ℝ) := by rw [hLh]; ring
    rw [e]
    calc 3 * (S.L : ℝ) * sp S.L S.k n ≤ 3 * (S.L : ℝ) * ((S.L : ℝ) ^ 2 * sp S.L S.k (q.1 : ℕ)) :=
          mul_le_mul_of_nonneg_left han (by positivity)
      _ = 3 * ((S.L : ℝ) ^ 3 * sp S.L S.k (q.1 : ℕ)) := by ring
      _ ≤ 3 * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (q.1 : ℕ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hML' hspj.le) (by norm_num)
  have hM0 : 0 ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (q.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) hspj.le
  show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  unfold sM at hd ⊢
  have a1 := dist_triangle (S.ef w) (levelPoint S n z₂) (cubeC hM hR (q := q))
  have a2 := dist_triangle (levelPoint S n z₂) (levelPoint S n z₁) (cubeC hM hR (q := q))
  have a3 := dist_triangle (levelPoint S n z₁) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm (levelPoint S n z₁) (S.ef x)] at a3
  have h10 : (((4 : ℕ) : ℝ) + 1) = 5 := by norm_num
  rw [h10]
  linarith [a1, a2, a3, hw', hlp, hx', hd, hbox, hM0]

/-- The first end of the bond of the layers carried by `b ∈ 𝖻(𝒪)` lies in the block of `b₋`. -/
lemma cm_lbOf_mem {S : SeqDom} {n : ℕ} (hn : n < S.k) {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hb : b ∈ bO S n) : LayerBump.initialFine (oldSeq S n) (lbOf hn b hb) ∈ blockN S n b.2 := by
  show dist (S.ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b hb))) (levelPoint S n b.2) ≤ sp S.L S.k n / 2
  have h := LayerBump.ef_initialFine (oldSeq S n) (lbOf hn b hb)
  change S.ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b hb)) = levelPoint S n b.2 at h
  rw [h, dist_self]
  exact div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos n).le (by norm_num)

/-- **`Ĉ` at a bond reads the configuration on the boxes of the coarse bonds whose central bond it carries.** -/
theorem chat_apply_local {S : SeqDom} {n : ℕ} (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {Q : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = U' κ x) (c : LBond (oldSeq S n))
    (hbox : ∀ hc : FromBO S n c, ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = hc.choose →
      (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q)
    (f : LBond (oldSeq S n) → Mat) :
    chat S n (RetainedUnit.Vq (hS S) S.mT S.k U n) f c = chat S n (RetainedUnit.Vq (hS S) S.mT S.k U' n) f c := by
  rw [chat_apply, chat_apply]
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, liftFL_of hc]
    refine CmapV_bond_congr (by have := hlev n; omega) hc.choose (fun c' hc' hb ν z hz => ?_) _
    have hsub := hbox hc c' hc' hb
    have hz1 : z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := inBc_deltaP hz.1
    have hz2 : z + unit _ ν ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := inBc_deltaP hz.2
    exact Vq_local_blocks S hn.le hlev hUU
      (fun w hw => hsub (Set.mem_biUnion hz1 hw)) (fun w hw => hsub (Set.mem_biUnion hz2 hw))
  · rw [liftFL_of_not hc, liftFL_of_not hc]

open scoped Classical in
/-- **`C` at a bond `b` reads its argument at `b` and on the blocks `B¹(c')` of the coarse bonds `c'` with central
bond `b`** (`Qt_restrictC'`). -/
lemma CmapV_bond_congr_input {S : SeqDom} {n : ℕ} (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    {X₁ X₂ : Form1 N (nn (hS S) S.mT S.k n)} (hb : X₁ b.1 b.2 = X₂ b.1 b.2)
    (hX : ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = b → ∀ ν z,
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z → X₁ ν z = X₂ ν z) :
    CmapV S n V X₁ b.1 b.2 = CmapV S n V X₂ b.1 b.2 := by
  have hr : restrictStarV S n X₁ b.1 b.2 = restrictStarV S n X₂ b.1 b.2 := by
    unfold restrictStarV
    split_ifs
    · exact hb
    · rfl
  set D₁ := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n X₁) with hD₁
  set D₂ := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n X₂) with hD₂
  have key : hmapV S n V D₁ b.1 b.2 = hmapV S n V D₂ b.1 b.2 := by
    unfold hmapV
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    rw [deltaB_apply, deltaB_apply]
    by_cases he : b.1 = (cb (hS S) S.mT S.k n c').1 ∧ b.2 = (cb (hS S) S.mT S.k n c').2
    · rw [if_pos he, if_pos he]
      have hbe : cb (hS S) S.mT S.k n c' = b := (Prod.ext he.1 he.2).symm
      have hc'O := (Finset.mem_filter.1 hc').2
      rw [hD₁, hD₂]
      dsimp only
      rw [Qt_restrictC' hroom V _ _ (restrictStarV S n X₁), Qt_restrictC' hroom V _ _ (restrictStarV S n X₂)]
      congr 3
      funext ν z
      by_cases hbz : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z
      · rw [restrictC_of_bond hbz, restrictC_of_bond hbz]
        unfold restrictStarV
        split_ifs
        · exact hX c' hc'O hbe ν z hbz
        · rfl
      · rw [restrictC_of_not_bond hbz, restrictC_of_not_bond hbz]
    · rw [if_neg he, if_neg he]
  show (restrictStarV S n X₁ - hmapV S n V D₁) b.1 b.2 = (restrictStarV S n X₂ - hmapV S n V D₂) b.1 b.2
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, key, hr]

open scoped Classical in
/-- **`C` applied to a form concentrated on `b` reads `V` only on the blocks `B¹(c')` containing `b`**: for the other
coarse bonds `c'` the argument of `Q̃(c')` vanishes on `B¹(c')` (`Qt_restrictC'`). -/
lemma CmapV_deltaB_congr {S : SeqDom} {n : ℕ} (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    {V V' : Config N (nn (hS S) S.mT S.k n)} (b'' b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (Z : Mat)
    (hVV : ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = b'' →
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 b.1 b.2 → ∀ ν z,
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z → V ν z = V' ν z) :
    CmapV S n V (deltaB b Z) b''.1 b''.2 = CmapV S n V' (deltaB b Z) b''.1 b''.2 := by
  classical
  set D := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n (deltaB b Z)) with hD
  set D' := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n (deltaB b Z)) with hD'
  have key : hmapV S n V D b''.1 b''.2 = hmapV S n V' D' b''.1 b''.2 := by
    unfold hmapV
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    rw [deltaB_apply, deltaB_apply]
    by_cases he : b''.1 = (cb (hS S) S.mT S.k n c').1 ∧ b''.2 = (cb (hS S) S.mT S.k n c').2
    · rw [if_pos he, if_pos he]
      have hbe : cb (hS S) S.mT S.k n c' = b'' := (Prod.ext he.1 he.2).symm
      have hc'O := (Finset.mem_filter.1 hc').2
      rw [hD, hD']
      dsimp only
      by_cases hin : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 b.1 b.2
      · rw [qc_local hroom (hVV c' hc'O hbe hin), Qt_local hroom (hVV c' hc'O hbe hin)]
      · -- the argument of `Q̃(c')` vanishes on `B¹(c')`
        have h0 : restrictC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 (restrictStarV S n (deltaB b Z)) =
            0 := by
          funext ν z
          by_cases hbz : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z
          · rw [restrictC_of_bond hbz]
            unfold restrictStarV
            split_ifs
            · rw [deltaB_apply, if_neg]
              · rfl
              · rintro ⟨e1, e2⟩
                exact hin (by subst e1; subst e2; exact hbz)
            · rfl
          · rw [restrictC_of_not_bond hbz]
            rfl
        rw [Qt_restrictC' hroom V _ _ (restrictStarV S n (deltaB b Z)),
          Qt_restrictC' hroom V' _ _ (restrictStarV S n (deltaB b Z)), h0, map_zero, map_zero, smul_zero,
          map_zero, map_zero]
    · rw [if_neg he, if_neg he]
  show (restrictStarV S n (deltaB b Z) - hmapV S n V D) b''.1 b''.2 =
    (restrictStarV S n (deltaB b Z) - hmapV S n V' D') b''.1 b''.2
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, key]

/-- **`Cδ_bZ` vanishes at `b''` unless `b'' = b` or `b''` is the central bond of a coarse bond `c'` whose block
`B¹(c')` contains `b`.** -/
lemma CmapV_deltaB_zero {S : SeqDom} {n : ℕ} (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (b'' b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (Z : Mat) (hne : b'' ≠ b)
    (hfar : ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = b'' →
      ¬ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 b.1 b.2) :
    CmapV S n V (deltaB b Z) b''.1 b''.2 = 0 := by
  classical
  have h1 : restrictStarV S n (deltaB b Z) b''.1 b''.2 = 0 := by
    unfold restrictStarV
    split_ifs
    · rw [deltaB_apply, if_neg]
      rintro ⟨e1, e2⟩
      exact hne (Prod.ext e1 e2)
    · rfl
  have h2 : hmapV S n V (fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
      RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n (deltaB b Z)))
      b''.1 b''.2 = 0 := by
    unfold hmapV
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun c' hc' => ?_
    rw [deltaB_apply]
    split_ifs with he
    · have hbe : cb (hS S) S.mT S.k n c' = b'' := (Prod.ext he.1 he.2).symm
      have hin := hfar c' (Finset.mem_filter.1 hc').2 hbe
      have h0 : restrictC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 (restrictStarV S n (deltaB b Z)) =
          0 := by
        funext ν z
        by_cases hbz : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z
        · rw [restrictC_of_bond hbz]
          unfold restrictStarV
          split_ifs
          · rw [deltaB_apply, if_neg]
            · rfl
            · rintro ⟨e1, e2⟩
              exact hin (by subst e1; subst e2; exact hbz)
          · rfl
        · rw [restrictC_of_not_bond hbz]
          rfl
      dsimp only
      rw [Qt_restrictC' hroom V _ _ (restrictStarV S n (deltaB b Z)), h0, map_zero, smul_zero, map_zero]
    · rfl
  show (restrictStarV S n (deltaB b Z) - hmapV S n V _) b''.1 b''.2 = 0
  rw [Pi.sub_apply, Pi.sub_apply, h1, h2, sub_zero]

open scoped Classical in
/-- **`Ĉ` at a bond reads its argument at the bond and on the boxes of the coarse bonds whose central bond it
carries.** -/
theorem chat_reads {S : SeqDom} {n : ℕ} (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (V : Config N (nn (hS S) S.mT S.k n)) {X : Set (Site (SequenceAverages.N0 (oldSeq S n)))}
    (c : LBond (oldSeq S n)) (hc0 : LayerBump.initialFine (oldSeq S n) c ∈ X)
    (hbox : ∀ hc : FromBO S n c, ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = hc.choose →
      (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ X)
    (f : LBond (oldSeq S n) → Mat) :
    chat S n V f c = chat S n V ((dataKind (oldSeq S n)).rest X f) c := by
  rw [chat_apply, chat_apply]
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, liftFL_of hc]
    have hbO := hc.choose_spec.1
    have hcl : lbOf hn hc.choose hbO = c := lbOf_eq hc.choose_spec.2
    refine CmapV_bond_congr_input (by have := hlev n; omega) V hc.choose ?_ fun c' hc' hb ν z hz => ?_
    · rw [formOfDataL_of_mem hn subset_rfl _ (b := hc.choose) hbO,
        formOfDataL_of_mem hn subset_rfl _ (b := hc.choose) hbO, hcl]
      show f c = if LayerBump.initialFine (oldSeq S n) c ∈ X then f c else 0
      rw [if_pos hc0]
    · by_cases hO : (ν, z) ∈ bO S n
      · rw [formOfDataL_of_mem hn subset_rfl _ (b := (ν, z)) hO,
          formOfDataL_of_mem hn subset_rfl _ (b := (ν, z)) hO]
        show _ = if LayerBump.initialFine (oldSeq S n) (lbOf hn (ν, z) hO) ∈ X then _ else 0
        rw [if_pos]
        have hz1 : z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := inBc_deltaP hz.1
        exact hbox hc c' hc' hb (Set.mem_biUnion hz1 (cm_lbOf_mem hn hO))
      · rw [formOfDataL_of_not _ (b := (ν, z)) hO, formOfDataL_of_not _ (b := (ν, z)) hO]
  · rw [liftFL_of_not hc, liftFL_of_not hc]

/-- **The walk sequence**: the old sequence with the block size `M_w = L^{m_w}`. -/
abbrev walkSeq (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) :
    SeqDom :=
  retainedBaseReblock (oldSeq S n) mw hmw hC

omit [NeZero N] in
/-- A domain which is wide for a sequence is wide for its old sequence. -/
lemma isWide_oldSeq {S : SeqDom} (n : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (h : S.IsWide ΩD) : (oldSeq S n).IsWide ΩD := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr fun z ⟨y, hy, hd⟩ => h z ⟨y, ?_, hd⟩
    have hy' : y ∈ (if 1 ≤ n then S.Ω 1 else ∅) := hy
    split_ifs at hy' with h1
    · exact hy'
    · exact absurd hy' (Set.notMem_empty y)

/-- **The Dirichlet domain of a step** (core, "The support of the step"): it is wide for the new sequence, hence for the
walk sequence of the old one. -/
instance fact_isWide_walkSeq (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) [h : Fact (S.IsWide ΩD)] :
    Fact ((walkSeq S n mw hmw hC).IsWide ΩD) := ⟨isWide_oldSeq n h.out⟩

instance fact_isWide_oldSeq (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))
    [h : Fact (S.IsWide ΩD)] : Fact ((oldSeq S n).IsWide ΩD) := ⟨isWide_oldSeq n h.out⟩

/-- **The bonds of `𝖻(𝒪)` start in the domain**: the Dirichlet domain of the step contains `Ω₁` of the new sequence with a
collar ("The support of the step", after `def:step-setting`), so that the bonds of `𝖻(𝒪)` lie in it. -/
def StepInDomain (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) : Prop :=
  ∀ b ∈ bO S n, levelPoint S n b.2 ∈ ΩD ∧ levelPoint S n (b.2 + unit _ b.1) ∈ ΩD

omit [NeZero N] in
/-- The bonds of `𝖻(𝒪)` have both ends in every domain which is wide for the new sequence: for `n ≥ 1` in `Ω_n ⊆ Ω₁`, by
the separation of `Ω_{n+1}` from the complement of `Ω_n`, for `n = 0` within `a₀` of `Ω₁`. -/
lemma stepIn_of_isWide {S : SeqDom} {n : ℕ} (hn : n < S.k) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (h : S.IsWide ΩD) : StepInDomain S n ΩD := by
  rcases h with h | h
  · exact fun b _ => ⟨h ▸ Set.mem_univ _, h ▸ Set.mem_univ _⟩
  have hs0 := Lattices.sp_pos (k := S.k) S.Lpos n
  have hs1 := Lattices.sp_pos (k := S.k) S.Lpos 1
  have hin : ∀ z ∈ S.Ω 1, z ∈ ΩD := fun z hz => h z ⟨z, hz, by rw [dist_self]; positivity⟩
  have hsp : sp S.L S.k (n + 1) = (S.L : ℝ) * sp S.L S.k n := by simp only [sp]; ring
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL' := mul_le_mul_of_nonneg_right hL hs0.le
  -- a point within `a_n` of `Ω_{n+1}` lies in `Ω_D`
  have key : ∀ z y, y ∈ S.Ω (n + 1) → dist z y ≤ sp S.L S.k n → z ∈ ΩD := fun z y hy hd => by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact h z ⟨y, hy, hd.trans (by have := S.sp_mono_one; linarith)⟩
    · have h1 : z ∈ S.Ω n := by
        simpa using S.layer_bonds_i_two hRM (Nat.succ_le_of_lt hn) hy (hd.trans (by rw [hsp]; linarith))
      exact hin z (S.Ω_anti hn0 h1)
  intro b hb
  have hd := CoreLean.RetainedUnit.dist_levelPoint_succ S hn.le b.2 b.1
  rcases hb with hb | hb
  · exact ⟨key _ _ hb (by rw [dist_self]; exact hs0.le), key _ _ hb (by rwa [dist_comm])⟩
  · exact ⟨key _ _ hb hd, key _ _ hb (by rw [dist_self]; exact hs0.le)⟩

omit [NeZero N] in
/-- The bonds of the layers which carry the bonds of `𝖻(𝒪)` are retained in `Ω_D`. -/
lemma retained_of_fromBO {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    (hn : n < S.k) {ΩD : Set (Tor (ellT S.L S.mT))} (hbO : StepInDomain S n ΩD) {c : LBond (walkSeq S n mw hmw hC)}
    (hc : FromBO S n c) : c ∈ BlockFormDirichlet.retainedLayerBonds (walkSeq S n mw hmw hC) ΩD := by
  obtain ⟨b, hb, hbc⟩ := hc
  have e1 : c.1.1 = n := (congrArg (fun p => p.1) hbc).symm
  have e2 : c.1.2.1 = levelPoint S n b.2 := (congrArg (fun p => p.2.1) hbc).symm
  have e3 : c.1.2.2 = b.1 := (congrArg (fun p => p.2.2) hbc).symm
  have hst : S.bend n (levelPoint S n b.2) b.1 = levelPoint S n (b.2 + unit _ b.1) := by
    rw [RetainedInteriorStraddling.levelPoint_step S hn.le]
    dsimp only [SeqDom.bend]
    congr 1
    funext i
    simp [SequenceIndex.step, Pi.single_apply]
  refine ⟨by rw [e2]; exact (hbO b hb).1, ?_⟩
  show S.bend c.1.1 c.1.2.1 c.1.2.2 ∈ ΩD
  rw [e1, e2, e3, hst]
  exact (hbO b hb).2

omit [NeZero N] in
/-- `stepIn_of_isWide` with the condition on the walk sequence: the products `RL^{m_M}` of the two sequences agree. -/
lemma stepIn_walk {S : SeqDom} {n mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hn : n < S.k) (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    {ΩD : Set (Tor (ellT S.L S.mT))} [h : Fact (S.IsWide ΩD)] : StepInDomain S n ΩD := by
  have hR' : 12 * S.L ≤ S.R * S.L ^ (S.mM - mw) := hR
  have hmw' : mw ≤ S.mM := hmw
  refine stepIn_of_isWide hn ?_ h.out
  calc 2 * S.L ≤ S.R * S.L ^ (S.mM - mw) := by omega
    _ ≤ S.R * S.L ^ (S.mM - mw) * S.L ^ mw := Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)
    _ = S.R * S.L ^ S.mM := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmw']

/-- **A box containing the first end of a bond `c ∈ 𝖻(𝒪)` in the support of `h̄_□` lies in `□̃⁴`**: the first end
is a site of the scale `≥ n - 1` in the support of `h_□` (`layer_scale`, `box_sub_enl4`). -/
theorem box_of_hW_at (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (c : LBond (oldSeq S n)) (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0)
    (hc : FromBO S n c) (y : Site (nn (hS S) S.mT S.k n)) (hz : hc.choose.2 ∈ DeltaP y (hS S)) :
    (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 4 := by
  have hbO := hc.choose_spec.1
  have hcl : lbOf hn hc.choose hbO = c := lbOf_eq hc.choose_spec.2
  have hx : LayerBump.initialFine (oldSeq S n) c ∈ blockN S n hc.choose.2 := by
    have := cm_lbOf_mem hn hbO
    rwa [hcl] at this
  have hsc : n ≤ (walkSeq S n mw hmw hC).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) c) + 1 := by
    have hl : c.scale ≤ (walkSeq S n mw hmw hC).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) c) + 1 :=
      (layer_scale (S := walkSeq S n mw hmw hC) hRM c).2
    have hs := scale_of_fromBO S n c hc
    omega
  exact box_sub_enl4 (walkSeq S n mw hmw hC) (n := n) (le_of_lt hn) hD hq hR2 hML y hz hx hW hsc

/-- **The boxes read by `Ĉ` at a bond in the support of `h̄_□` lie in `□̃⁴`**: the box of a coarse bond `c'` whose
central bond is carried by `c` contains the first end of `c`, a site of the scale `≥ n - 1` in the support of `h_□`
(`box_sub_enl4`). -/
theorem box_of_hW (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (c : LBond (oldSeq S n)) (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0)
    (hc : FromBO S n c) (c' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)))
    (hb : cb (hS S) S.mT S.k n c' = hc.choose) :
    (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆
      enl (S := walkSeq S n mw hmw hC) q 4 := by
  have hz : hc.choose.2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := by
    rw [← hb]
    exact inBc_deltaP (bondBc_bZero (by have := hlev n; omega) (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1).1
  exact box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW hc _ hz

omit [NeZero N] in
/-- **A cube whose `h_□` does not vanish at the first end of a bond of `𝖻(𝒪)` has the index `n`** (the remark before
`lem:unit-form-walks`): the old sequence has no domains of an index `> n`, so the cube's grid cell in `Ω_j \ Ω_{j+1}`
forces `j ≤ n`; if `j < n`, the cell has a point outside `Ω_n` within `M_wa_j ≤ Ma_n` of the centre, the first end is
within `⅔M_wa_j` of the centre and within `a_n` of a point of `𝒪 = Ω_{n+1}`, against the separation
`setDist(Ω_nᶜ, Ω_{n+1}) > RMa_n` of the new sequence (`R ≥ 3`). -/
theorem index_eq_of_hW (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hR3 : 3 ≤ S.R) (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (c : LBond (oldSeq S n)) (hc : FromBO S n c)
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) : (q.1 : ℕ) = n := by
  set T := walkSeq S n mw hmw hC
  have hWC := isWalkCube_of_InD hM hR (inD_of_inDdir T hM hR hD hq)
  obtain ⟨G₀, -, hGc, hGΩ, hGn⟩ := hWC.cellb
  set j : ℕ := (q.1 : ℕ)
  -- `j ≤ n`
  have hjn : j ≤ n := by
    by_contra hj
    apply hGn
    have h0 : T.Ω j = ∅ := by
      show (if j ≤ n then S.Ω j else ∅) = ∅
      rw [if_neg hj]
    rw [h0] at hGΩ
    exact hGΩ.trans (Set.empty_subset _)
  refine le_antisymm hjn ?_
  by_contra hlt
  push_neg at hlt
  -- a point of the cell outside `Ω_n`
  obtain ⟨p, hpc, hpn⟩ := Set.not_subset.1 hGn
  have hpn' : p ∉ S.Ω n := by
    intro hp
    apply hpn
    show p ∈ (if j + 1 ≤ n then S.Ω (j + 1) else ∅)
    rw [if_pos (by omega)]
    exact S.Ω_anti (by omega) hp
  have hpd : dist p (qT (ellT T.L T.mT) (cen ((WalkBridge.toScales T hM hR).s q.1) q.2)) ≤ sM T j :=
    Metric.mem_closedBall.1 (hGc hpc)
  -- the first end is within `a_n` of a point of `𝒪`
  have hbO := hc.choose_spec.1
  have hef : S.ef (LayerBump.initialFine (oldSeq S n) c) = levelPoint S n hc.choose.2 := by
    have h := LayerBump.ef_initialFine (oldSeq S n) c
    rw [← hc.choose_spec.2] at h
    exact h
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨x', hx'O, hx'd⟩ : ∃ x' ∈ S.Ω (n + 1), dist (levelPoint S n hc.choose.2) x' ≤ sp S.L S.k n := by
    rcases hbO with h1 | h1
    · exact ⟨_, h1, by rw [dist_self]; exact hspn.le⟩
    · refine ⟨_, h1, ?_⟩
      rw [dist_levelPoint S hn.le, Blocks.dinf_comm]
      have := dinf_add_unit hc.choose.2 hc.choose.1
      have h1' : (Blocks.dinf (hc.choose.2 + unit _ hc.choose.1) hc.choose.2 : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
  have hd := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hW)
  -- the separation of the new sequence at the index `n`
  have hs := S.sep n (by omega) hn ⟨p, hpn'⟩ ⟨x', hx'O⟩
  have hsd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hpn' hx'O
  have hpx : @dist (Tor (ellT S.L S.mT)) _ p x' ≤ sM T j + 2 / 3 * sM T j + sp S.L S.k n := by
    have hefT : T.ef (LayerBump.initialFine (oldSeq S n) c) = levelPoint S n hc.choose.2 := hef
    rw [hefT] at hd
    have e1 : @dist (Tor (ellT S.L S.mT)) _ p (cubeC (S := T) hM hR (q := q)) ≤ sM T j := hpd
    have e2 : @dist (Tor (ellT S.L S.mT)) _ (cubeC (S := T) hM hR (q := q)) (levelPoint S n hc.choose.2) <
        2 / 3 * sM T j := (dist_comm _ _).trans_lt hd
    have a1 := dist_triangle (α := Tor (ellT S.L S.mT)) p (cubeC (S := T) hM hR (q := q)) x'
    have a2 := dist_triangle (α := Tor (ellT S.L S.mT)) (cubeC (S := T) hM hR (q := q))
      (levelPoint S n hc.choose.2) x'
    linarith
  -- `M_wa_j ≤ Ma_n`
  have hsMj : sM T j ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    unfold sM
    refine mul_le_mul ?_ ?_ (Lattices.sp_pos (k := S.k) S.Lpos _).le (Nat.cast_nonneg _)
    · exact_mod_cast Nat.pow_le_pow_right S.Lpos hmw
    · unfold sp
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjn) (by unfold eta; positivity)
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  have hR3' : (3 : ℝ) ≤ S.R := by exact_mod_cast hR3
  have hsep' : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n =
      (S.R : ℝ) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) := by push_cast; ring
  rw [hsep'] at hs
  have hMa : 0 ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by positivity
  have h3 := mul_le_mul_of_nonneg_right hR3' hMa
  have h1 : sp S.L S.k n ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    simpa using mul_le_mul_of_nonneg_right hM1 hspn.le
  linarith

/-- **(W2) locality of `𝒞^U_□ = h̄_□²Ĉ`**: at a bond in the support of `h̄_□`, `Ĉ` depends on the configuration on
`□̃⁹` only, for every cube `□ ∈ 𝒟` (`box_of_hW`, `chat_apply_local`). -/
theorem termCU_local (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (U U' : Config N (nn (hS S) S.mT S.k 0))
    (hUU : ∀ κ (x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      x ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
      x + unit (SequenceAverages.N0 (walkSeq S n mw hmw hC)) κ ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
      U κ x = U' κ x) (c : LBond (oldSeq S n))
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) (f : LBond (oldSeq S n) → Mat) :
    chat S n (RetainedUnit.Vq (hS S) S.mT S.k U n) f c = chat S n (RetainedUnit.Vq (hS S) S.mT S.k U' n) f c :=
  chat_apply_local hn hlev (Q := enl (S := walkSeq S n mw hmw hC) q 9) hUU c (fun hc c' _ hb =>
    (box_of_hW S hn mw hmw hC hD hlev hR2 hRM hML q hq c hW hc c' hb).trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))) f

omit [NeZero N] in
open scoped Classical in
/-- `R_{𝖻(𝒪)}` of the data concentrated on a bond carried by no bond of `𝖻(𝒪)` vanishes. -/
lemma formOfDataL_single_not {S : SeqDom} {n : ℕ} (hn : n < S.k) {c : LBond (oldSeq S n)} (hc : ¬ FromBO S n c)
    (Z : Mat) : formOfDataL S n (bO S n) (Pi.single c Z) = 0 := by
  funext μ z
  by_cases hO : (μ, z) ∈ bO S n
  · rw [formOfDataL_of_mem hn subset_rfl _ (b := (μ, z)) hO, Pi.single_eq_of_ne]
    · rfl
    · intro h'
      exact hc (by rw [← h']; exact fromBO_lbOf hn hO)
  · exact formOfDataL_of_not _ (b := (μ, z)) hO

open scoped Classical in
/-- **(W2) locality of `𝒞^T_□ = h̄_□²Ĉᵀ`**: at a bond `c` in the support of `h̄_□`, `Ĉᵀμ(c)` is determined by the
pairings `⟨μ, Ĉδ_cZ⟩`, and `Ĉδ_cZ` reads the configuration on the boxes containing the bond of `c` only
(`CmapV_deltaB_congr`), which lie in `□̃⁴` (`box_of_hW_at`). -/
theorem termCT_local (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (U U' : Config N (nn (hS S) S.mT S.k 0))
    (hUU : ∀ κ (x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      x ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
      x + unit (SequenceAverages.N0 (walkSeq S n mw hmw hC)) κ ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
      U κ x = U' κ x) (c : LBond (oldSeq S n))
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) (μ : LBond (oldSeq S n) → Mat) :
    chatT S n (RetainedUnit.Vq (hS S) S.mT S.k U n) μ c = chatT S n (RetainedUnit.Vq (hS S) S.mT S.k U' n) μ c := by
  have hpair : ∀ (V : Config N (nn (hS S) S.mT S.k n)) (Z : Mat), ntr (Z * chatT S n V μ c) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (chat S n V (Pi.single c Z)) := fun V Z => by
    rw [← wpair_single, wpair_symm, chatT_spec]
  refine eq_of_ntr_mul fun Z => ?_
  suffices key : chat S n (RetainedUnit.Vq (hS S) S.mT S.k U n) (Pi.single c Z) =
      chat S n (RetainedUnit.Vq (hS S) S.mT S.k U' n) (Pi.single c Z) by
    rw [hpair, hpair, key]
  funext c''
  rw [chat_apply, chat_apply]
  by_cases hc'' : FromBO S n c''
  · rw [liftFL_of hc'', liftFL_of hc'']
    by_cases hc : FromBO S n c
    · have hbO := hc.choose_spec.1
      have hcl : lbOf hn hc.choose hbO = c := lbOf_eq hc.choose_spec.2
      rw [← hcl, formOfDataL_single hn hbO]
      refine CmapV_deltaB_congr (by have := hlev n; omega) hc''.choose hc.choose Z
        fun c' _ _ hin ν z hbz => ?_
      have hbox := (box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW hc
        (RetainedUnit.cm (hS S) S.mT S.k n c') (inBc_deltaP hin.1)).trans (CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num))
      exact Vq_local_blocks S hn.le hlev (Q := enl (S := walkSeq S n mw hmw hC) q 9) hUU
        (fun w hw => hbox (Set.mem_biUnion (inBc_deltaP hbz.1) hw))
        (fun w hw => hbox (Set.mem_biUnion (inBc_deltaP hbz.2) hw))
    · rw [formOfDataL_single_not hn hc]
      show CmapVL S n _ 0 _ _ = CmapVL S n _ 0 _ _
      rw [map_zero, map_zero]
  · rw [liftFL_of_not hc'', liftFL_of_not hc'']

open scoped Classical in
/-- **(W2) locality of the `𝒢` part of `𝒦^U_□`**: at a bond `c` in the support of `h̄_□`, `(𝒢X)(b_c)` is
determined by `Σ_{y,x}ntr(B̃_{y,x}(δ_bZ)B̃_{y,x}(X))` (`g2op_spec`); `B̃_{y,x}(δ_bZ)` vanishes unless `b` is a bond of the
block of `y` (`Btil_zero_of_block`), and then `B̃_{y,x}` reads the configuration on that block (`Btil_local`), which
lies in the box of `y`, and the box lies in `□̃⁴` (`box_of_hW_at`). -/
theorem termKU_local (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (U U' : Config N (nn (hS S) S.mT S.k 0))
    (hUU : ∀ κ (x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      x ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
      x + unit (SequenceAverages.N0 (walkSeq S n mw hmw hC)) κ ∈ enl (S := walkSeq S n mw hmw hC) q 9 →
      U κ x = U' κ x) (c : LBond (oldSeq S n))
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) (X : Form1 N (nn (hS S) S.mT S.k n)) :
    liftFL S n (g2op S n (RetainedUnit.Vq (hS S) S.mT S.k U n) X) c =
      liftFL S n (g2op S n (RetainedUnit.Vq (hS S) S.mT S.k U' n) X) c := by
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, liftFL_of hc]
    have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
    refine eq_of_ntr_mul fun Z => ?_
    rw [← pF_deltaB, ← pF_deltaB, g2op_spec, g2op_spec]
    unfold G2bil
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    set w := up (hS S) S.mT S.k n y
    by_cases hin : AxialReference.Bm w (hS S) hc.choose.2 ∧
      AxialReference.Bm w (hS S) (hc.choose.2 + unit _ hc.choose.1)
    · -- `V` and `V'` agree on the block of `w`, which lies in `□̃⁹`
      have hbox := (box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW hc w
        (inBc_deltaP (μ := 0) (Or.inl hin.1))).trans (CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num))
      have hloc := CoreLean.RetainedUnit.Btil_congr_cfg (N := N) hroom (y := w) (V := RetainedUnit.Vq (hS S) S.mT S.k U n)
        (V' := RetainedUnit.Vq (hS S) S.mT S.k U' n) (fun ρ z hz hz' =>
          Vq_local_blocks S hn.le hlev (Q := enl (S := walkSeq S n mw hmw hC) q 9) hUU
            (fun v hv => hbox (Set.mem_biUnion (inBc_deltaP (μ := 0) (Or.inl hz)) hv))
            (fun v hv => hbox (Set.mem_biUnion (inBc_deltaP (μ := 0) (Or.inl hz')) hv))) x
      rw [hloc]
    · -- `B̃_{w,x}(δ_bZ) = 0`
      have h0 : ∀ V : Config N (nn (hS S) S.mT S.k n), Btil V w (hS S) x (deltaB hc.choose Z) = 0 :=
        fun V => Btil_zero_of_block hroom V w x _ fun ρ z hz hz' => by
          rw [deltaB_apply, if_neg]
          rintro ⟨e1, e2⟩
          subst e1; subst e2
          exact hin ⟨hz, hz'⟩
      rw [h0, h0, Matrix.zero_mul, Matrix.zero_mul]
  · rw [liftFL_of_not hc, liftFL_of_not hc]

omit [NeZero N] in
/-- The support of `h_□` lies in `□̃⁴`. -/
lemma mem_enl4_of_hW {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR ΩD) {q : Cube T hM hR} {x : Site (SequenceAverages.N0 T)}
    (hW : hWDir T hM hR hD q x ≠ 0) : x ∈ enl q 4 := by
  have hd := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hW)
  show dist (T.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM T q.1
  have : 0 ≤ sM T q.1 := mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos (k := T.k) T.Lpos _).le
  push_cast
  linarith

open scoped Classical in
/-- **(W1) the term `𝒞^T_□` reads its input on `□̃⁴`**: `Ĉᵀμ(c)` is determined by `Σ_{c''}ntr(μ(c'')(Ĉδ_cZ)(c''))`,
and `(Ĉδ_cZ)(c'')` vanishes unless `c'' = c` or `c''` carries the central bond of a coarse bond whose block contains
the bond of `c` (`CmapV_deltaB_zero`); such `c''` have their first ends in a box containing the bond of `c`, which lies
in `□̃⁴` (`box_of_hW_at`). -/
theorem termCT_reads (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (V : Config N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n))
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) (μ : LBond (oldSeq S n) → Mat) :
    chatT S n V μ c = chatT S n V ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q 4) μ) c := by
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hpair : ∀ (μ' : LBond (oldSeq S n) → Mat) (Z : Mat), ntr (Z * chatT S n V μ' c) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ' (chat S n V (Pi.single c Z)) := fun μ' Z => by
    rw [← wpair_single, wpair_symm, chatT_spec]
  refine eq_of_ntr_mul fun Z => ?_
  rw [hpair, hpair, wpair_apply, wpair_apply]
  refine Finset.sum_congr rfl fun c'' _ => ?_
  by_cases hz : chat S n V (Pi.single c Z) c'' = 0
  · rw [hz, Matrix.mul_zero, Matrix.mul_zero]
  have hmem : LayerBump.initialFine (oldSeq S n) c'' ∈ enl (S := walkSeq S n mw hmw hC) q 4 := by
    rw [chat_apply] at hz
    by_cases hc'' : FromBO S n c''
    · rw [liftFL_of hc''] at hz
      by_cases hc : FromBO S n c
      · have hbO := hc.choose_spec.1
        have hcl : lbOf hn hc.choose hbO = c := lbOf_eq hc.choose_spec.2
        rw [← hcl, formOfDataL_single hn hbO] at hz
        by_cases heq : hc''.choose = hc.choose
        · have hcc : c'' = c := by
            have e := hc''.choose_spec.2
            rw [heq] at e
            exact Subtype.ext (e.symm.trans hc.choose_spec.2)
          rw [hcc]
          exact mem_enl4_of_hW hD hW
        · by_contra hnot
          apply hz
          refine CmapV_deltaB_zero hroom V _ _ Z heq fun c' _ hb hin => hnot ?_
          have hbox := box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW hc
            (RetainedUnit.cm (hS S) S.mT S.k n c') (inBc_deltaP hin.1)
          have hz2 : hc''.choose.2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := by
            rw [← hb]
            exact inBc_deltaP (bondBc_bZero hroom (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1).1
          have hx := cm_lbOf_mem hn hc''.choose_spec.1
          rw [lbOf_eq hc''.choose_spec.2] at hx
          exact hbox (Set.mem_biUnion hz2 hx)
      · exfalso
        apply hz
        rw [formOfDataL_single_not hn hc]
        show CmapVL S n V 0 _ _ = 0
        rw [map_zero]
        rfl
    · exact absurd (liftFL_of_not hc'' _) hz
  have hr : (dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q 4) μ c'' = μ c'' := if_pos hmem
  rw [hr]

open scoped Classical in
/-- **(W1) the `𝒢` part of `𝒦^U_□` reads its input on `□̃⁴`**: `(𝒢X)(b_c)` is determined by
`Σ_{y,x}ntr(B̃_{y,x}(δ_bZ)B̃_{y,x}(X))`, the first factor vanishes unless `b` is a bond of the block of `y`, and then
`B̃_{y,x}` reads `X` on that block (`Btil_restP`), whose bonds carry bonds of the layers with first ends in the box of
`y`, which lies in `□̃⁴` (`box_of_hW_at`). -/
theorem termKU_reads (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (V : Config N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n))
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) (f : LBond (oldSeq S n) → Mat) :
    liftFL S n (g2op S n V (formOfDataL S n (bO S n) f)) c =
      liftFL S n (g2op S n V (formOfDataL S n (bO S n)
        ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q 4) f))) c := by
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, liftFL_of hc]
    have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
    refine eq_of_ntr_mul fun Z => ?_
    rw [← pF_deltaB, ← pF_deltaB, g2op_spec, g2op_spec]
    unfold G2bil
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    set w := up (hS S) S.mT S.k n y
    by_cases hin : AxialReference.Bm w (hS S) hc.choose.2 ∧
      AxialReference.Bm w (hS S) (hc.choose.2 + unit _ hc.choose.1)
    · have hbox := box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW hc w
        (inBc_deltaP (μ := 0) (Or.inl hin.1))
      have hX : restP (AxialReference.Bm w (hS S)) (formOfDataL S n (bO S n) f) =
          restP (AxialReference.Bm w (hS S)) (formOfDataL S n (bO S n)
            ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q 4) f)) := by
        funext ρ z
        by_cases hbz : AxialReference.Bm w (hS S) z ∧ AxialReference.Bm w (hS S) (z + unit _ ρ)
        · rw [restP_apply_of _ _ hbz.1 hbz.2, restP_apply_of _ _ hbz.1 hbz.2]
          by_cases hO : (ρ, z) ∈ bO S n
          · rw [formOfDataL_of_mem hn subset_rfl _ (b := (ρ, z)) hO,
              formOfDataL_of_mem hn subset_rfl _ (b := (ρ, z)) hO]
            have hmem : LayerBump.initialFine (oldSeq S n) (lbOf hn (ρ, z) hO) ∈
                enl (S := walkSeq S n mw hmw hC) q 4 :=
              hbox (Set.mem_biUnion (inBc_deltaP (μ := 0) (Or.inl hbz.1)) (cm_lbOf_mem hn hO))
            exact (if_pos hmem).symm
          · rw [formOfDataL_of_not _ (b := (ρ, z)) hO, formOfDataL_of_not _ (b := (ρ, z)) hO]
        · have h0 : ∀ X : Form1 N (nn (hS S) S.mT S.k n), restP (AxialReference.Bm w (hS S)) X ρ z = 0 :=
            fun X => by simp [restP, hbz]
          rw [h0, h0]
      rw [Btil_restP hroom V w x (formOfDataL S n (bO S n) f),
        Btil_restP hroom V w x (formOfDataL S n (bO S n) _), hX]
    · have h0 : Btil V w (hS S) x (deltaB hc.choose Z) = 0 :=
        Btil_zero_of_block hroom V w x _ fun ρ z hz hz' => by
          rw [deltaB_apply, if_neg]
          rintro ⟨e1, e2⟩
          subst e1; subst e2
          exact hin ⟨hz, hz'⟩
      rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  · rw [liftFL_of_not hc, liftFL_of_not hc]

/-- **(W1) the term `𝒞^U_□` reads its input on `□̃⁴`**: at a bond in the support of `h̄_□`, `Ĉf = Ĉ(1_{□̃⁴}f)`
(`chat_reads`, `box_of_hW`; the first end of the bond lies in the support of `h_□`, within `⅔Ma_j` of the centre). -/
theorem termCU_reads (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (V : Config N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n))
    (hW : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0) (f : LBond (oldSeq S n) → Mat) :
    chat S n V f c = chat S n V ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q 4) f) c := by
  refine chat_reads hn hlev V c ?_ (fun hc c' _ hb => box_of_hW S hn mw hmw hC hD hlev hR2 hRM hML q hq c hW hc c' hb) f
  have hd := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hW)
  show dist ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) c)) (cubeC hM hR (q := q)) ≤
    (((4 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1
  have : 0 ≤ sM (walkSeq S n mw hmw hC) q.1 :=
    mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos (k := (walkSeq S n mw hmw hC).k) (walkSeq S n mw hmw hC).Lpos _).le
  push_cast
  linarith

end WalkFamilies
end CoreLean

end
