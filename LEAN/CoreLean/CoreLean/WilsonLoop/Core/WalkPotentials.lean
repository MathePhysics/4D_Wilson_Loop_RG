module

public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.CubeParameters
public import CoreLean.WilsonLoop.Core.WalkTails

@[expose] public section

/-!
# The potentials of a family of walk terms

The proof of `lem:tail-potentials` (Core, `BALABAN_CORE.tex`) for a general family `(K_ι)` of walk terms on data. The domain of a walk is the set
of the cubes of a grid `g` which meet `X(ω)`, a connected union, and the potential of a union `Y` is the sum of the terms whose walks have the
domain `Y`.

* `RWalk.dom`, `RWalk.isConn_dom`, `RWalk.X_subset`: the domain of a walk.
* `linSize_le_card`: a connected union of `m` cubes has the linear size at most `3(m - 1)`; `linSize_union_le`.
* `RWalk.exp_linSize_le`: `e^{κd(Y(ω))} ≤ e^{45κ}e^{δd_ω(y, y')/2}` (`eq:tail-walk-length`), from `lem:parameter-walks`.
* `walkPot`: the potentials; `sum_walkPot`, `walkPot_congr`, `walkPot_gauge`, `walkPot_analyticAt`, `walkPot_eq_zero`, `norm_walkPot_le`.
* `IsWalkFamily.coef`: a family with coefficients of a modulus at most one.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedUnit CoreLean.WilsonLoop
  CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-! ### The domain of a walk -/

/-- **The domain `Y(ω)`** of a walk: the cubes of the grid which meet the points within the distance `ρ` of `X(ω)`, in units of the
spacing. -/
def RWalk.dom (g : CubeGrid (SequenceAverages.N0 S)) (ρ : ℕ) (ω : RWalk hD RW) : Finset g.Idx := ω.plusCubes g ρ

variable {g : CubeGrid (SequenceAverages.N0 S)} {ρ : ℕ}

theorem RWalk.isConn_dom (ω : RWalk hD RW) : IsConn (ω.dom g ρ) := RWalk.isConn_plusCubes g ρ ω

theorem RWalk.X_subset (ω : RWalk hD RW) : ω.X ⊆ cubeSet g (ω.dom g ρ) := fun _ hx =>
  RWalk.cubeOf_mem_plusCubes g ρ hx (by rw [Blocks.dinf_self]; exact Nat.zero_le _)

/-- A connected union of `m` cubes has the linear size at most `3(m - 1)`. -/
theorem linSize_le_card {n : ℕ} [NeZero n] {g : CubeGrid n} {Y : Finset g.Idx} (hY : IsConn Y) : g.linSize Y ≤ 3 * ((#Y : ℝ) - 1) := by
  have h := linSizeRel_le_sum_linSizeRel_of_subset (g := g) (∅ : Finset (Fin 0)) hY (fun _ => ∅) (by simp) (by simp) (fun _ => ∅) (by simp)
  simp only [biUnion_empty, linSizeRel_empty_right, sum_empty, sdiff_empty, card_empty, Nat.cast_zero] at h
  linarith only [h]

/-- The linear size of the union of two connected unions with a common cube. -/
theorem linSize_union_le {n : ℕ} [NeZero n] {g : CubeGrid n} {Y Y' : Finset g.Idx} (hY : IsConn Y) (hY' : IsConn Y') (h : (Y ∩ Y').Nonempty) :
    g.linSize (Y ∪ Y') ≤ g.linSize Y + g.linSize Y' + 3 := by
  classical
  have h1 := linSizeRel_le_sum_linSize_add (g := g) (D := ∅) (hY.union hY' h) {Y, Y'} (by
    intro Z hZ; rcases mem_insert.1 hZ with rfl | hZ
    · exact hY
    · rw [mem_singleton.1 hZ]; exact hY') (by rw [biUnion_insert, singleton_biUnion, union_empty]; rfl)
  rw [linSizeRel_empty_right, components_empty, card_empty, Nat.cast_zero, add_zero] at h1
  by_cases e : Y = Y'
  · subst e
    rw [union_self]
    have := g.linSizeRel_nonneg Y ∅
    rw [linSizeRel_empty_right] at this
    linarith only [this]
  · rw [sum_pair e, card_pair e] at h1
    push_cast at h1
    linarith only [h1]

/-- **The length of a walk controls the linear size of its domain** (`eq:tail-walk-length`): `e^{κd(Y(ω))} ≤ e^{45κ}e^{δd_ω(y, y')/2}` for
`δM ≥ 3·2¹⁴κ`. -/
theorem RWalk.exp_linSize_le {n : ℕ} (hn : S.Ω (n + 1) = ∅) (hg : 4 * ((20 + 2 * RW) * sM S n + 2 * ρ * eta S.L S.k) < g.side * eta S.L S.k) {κ δ : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hδg : 2 ^ 14 * (3 * κ) * sp S.L S.k n ≤ δ * (g.side * eta S.L S.k)) (ω : RWalk hD RW) (y y' : Site (SequenceAverages.N0 S)) :
    Real.exp (κ * g.linSize (ω.dom g ρ)) ≤ Real.exp (45 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
  have h1 := norm_cubeParam_le_of_side (g := g) (ρ := ρ) hn hg (Yc := ∅)
    (s := fun _ => (Real.exp (3 * κ) : ℂ)) (κ := 3 * κ) (by positivity) hδ hδg
    (fun _ _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]) ω y y'
  have e : ‖cubeParam g ρ ∅ (fun _ => (Real.exp (3 * κ) : ℂ)) ω‖ = Real.exp (3 * κ * #(ω.dom g ρ)) := by
    rw [cubeParam, prod_const, sdiff_empty, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]
    rfl
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left (linSize_le_card (ω.isConn_dom (g := g) (ρ := ρ))) hκ
  calc Real.exp (κ * g.linSize (ω.dom g ρ)) ≤ Real.exp (-(3 * κ)) * Real.exp (3 * κ * #(ω.dom g ρ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [h2])
    _ ≤ Real.exp (-(3 * κ)) * (Real.exp (16 * (3 * κ)) * Real.exp (δ / 2 * ω.dist y y')) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The length of a walk with two distant cubes**: if the points `z₀` and `x` of the enlarged cubes with the numbers `i ≤ j` have a weighted distance
of more than `r`, the length is at least `r - 2D_c`. -/
theorem RWalk.sub_dist_of_cubes (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {r : ℝ} (ω : RWalk hD RW) {i j : ℕ} (hij : i ≤ j)
    (hj : j < ω.cubes.length) {z₀ x : Site (SequenceAverages.N0 S)}
    (hz₀ : z₀ ∈ enl (ω.cubes[i]'(hij.trans_lt hj)).1 ((ω.cubes[i]'(hij.trans_lt hj)).2 + 9))
    (hx : x ∈ enl (ω.cubes[j]).1 ((ω.cubes[j]).2 + 9)) (h : r < S.dF z₀ x) (y y' : Site (SequenceAverages.N0 S)) :
    r - 2 * diamC S RW ≤ ω.dist y y' := by
  rw [ω.dist_eq]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro d ⟨z, hz, rfl⟩
  have h1 := dF_cube_le hsep ω (List.getElem_mem (hij.trans_lt hj)) hz₀ (hz i (hij.trans_lt hj))
  have h2 := dF_cube_le hsep ω (List.getElem_mem hj) (hz j hj) hx
  have h3 := dF_chain (S := S) (fun k => z (i + k)) (j - i)
  have h4 : ∑ k ∈ Finset.range (j - i), S.dF (z (i + k)) (z (i + (k + 1))) ≤
      ∑ k ∈ Finset.range (ω.cubes.length - 1), S.dF (z k) (z (k + 1)) := by
    show ∑ k ∈ Finset.range (j - i), S.dF (z (i + k)) (z (i + k + 1)) ≤ _
    rw [← Finset.sum_Ico_eq_sum_range (fun k => S.dF (z k) (z (k + 1))) i j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      fun _ _ _ => S.dF_nonneg _ _
  simp only [Nat.add_zero, Nat.add_sub_cancel' hij] at h3
  have h6 := S.dF_triangle z₀ (z i) x
  have h7 := S.dF_triangle (z i) (z j) x
  unfold pathCost
  linarith only [h, h1, h2, h3, h4, h6, h7, S.dF_nonneg y (z 0), S.dF_nonneg (z (ω.cubes.length - 1)) y']

/-- **The length of a composed walk whose second part is long.** -/
theorem RWalk.sub_dist_compose (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {r : ℝ} {ω₁ ω₂ : RWalk hD RW} (hl : ω₁.Linked ω₂) (h : ¬ ω₂.Within r)
    (y y' : Site (SequenceAverages.N0 S)) : r - 2 * diamC S RW ≤ (RWalk.compose hl).dist y y' := by
  unfold RWalk.Within at h
  push Not at h
  obtain ⟨x, hx, hxr⟩ := h
  obtain ⟨cb, hcb, hxcb⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨l, hl', rfl⟩ := List.getElem_of_mem hcb
  obtain ⟨z₀, hz₀⟩ := exists_mem_enl hD (ω₂.mem _ ω₂.first_mem).1 0
  have h0 : 0 < ω₂.cubes.length := List.length_pos_of_ne_nil ω₂.ne
  have hfirst : ω₂.first = ω₂.cubes[0] := List.head_eq_getElem ω₂.ne
  have hc : (RWalk.compose hl).cubes = ω₁.cubes ++ ω₂.cubes := rfl
  have e : ∀ k (hk : k < ω₂.cubes.length), (RWalk.compose hl).cubes[ω₁.cubes.length + k]'(by rw [hc, List.length_append]; omega) =
      ω₂.cubes[k] := fun k hk => by
    simp only [hc]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  refine RWalk.sub_dist_of_cubes hsep _ (i := ω₁.cubes.length + 0) (j := ω₁.cubes.length + l) (by omega)
    (by rw [hc, List.length_append]; omega) (z₀ := z₀) (x := x) ?_ ?_ (hxr z₀ hz₀) y y'
  · rw [e 0 h0, ← hfirst]
    exact tcube_mono S ω₂.first.1.1 _ (Nat.zero_le _) hz₀
  · rw [e l hl']
    exact hxcb

/-! ### Families with coefficients -/

variable {N : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}

/-- A family of walk terms with coefficients of a modulus at most one. -/
theorem IsWalkFamily.coef {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {p : ℤ} {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₂s : κ₂.IsSeminormKind) (a : I → ℂ) (ha : ∀ ι, ‖a ι‖ ≤ 1) : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b fun ι Φ => a ι • K ι Φ :=
  { h with
    reads_last := fun ι Φ hΦ f => congrArg (a ι • ·) (h.reads_last ι Φ hΦ f)
    vanishes_first := fun ι Φ hΦ f y hy => by
      show κ₂.blk Φ.U (a ι • K ι Φ f) y = 0
      rw [hκ₂.smul, h.vanishes_first ι Φ hΦ f y hy, mul_zero]
    bound := fun ι Φ hΦ f y hy => by
      show κ₂.blk Φ.U (a ι • K ι Φ f) y ≤ _
      rw [hκ₂.smul]
      exact (mul_le_of_le_one_left (hκ₂.nonneg _ _ _) (ha ι)).trans (h.bound ι Φ hΦ f y hy)
    local_quad := fun ι Φ Φ' hE => congrArg (a ι • ·) (h.local_quad ι Φ Φ' hE)
    holo := fun ι U v _ _ _ φ hv hadm => (h.holo ι U v φ hv hadm).fun_const_smul
    covariant := fun ι Φ u hu hΦ hΦu f => by
      show a ι • K ι (Φ.gauge u) (κ₁.act u f) = κ₂.act u (a ι • K ι Φ f)
      obtain ⟨T, hT⟩ := hκ₂s.act_clm u
      rw [h.covariant ι Φ u hu hΦ hΦu f, hT, hT, map_smul] }

/-! ### The potentials -/

variable [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

variable (g ρ ω K) in
/-- **The potential of a union `Y` of cubes**: the sum of the terms whose walks have the domain `Y`. -/
def walkPot (Y : Finset g.Idx) (Φ : Quad S N) (f : LBond S → Mat) : LBond S → Mat := ∑' ι : {ι // (ω ι).dom g ρ = Y}, K ι.1 Φ f

theorem dom_X_subset {Y : Finset g.Idx} (ι : {ι // (ω ι).dom g ρ = Y}) : (ω ι.1).X ⊆ cubeSet g Y := by
  have h := (ω ι.1).X_subset (g := g) (ρ := ρ)
  rwa [ι.2] at h

section

variable (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM)
  (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ) {Y : Finset g.Idx}

include hK

omit [NeZero N] in
/-- **The locality**: the potential depends on the quadruple and on the data on the part of `Y` in the zone of the walks only. -/
theorem walkPot_congr {Φ Φ' : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (hE : Φ.EqOn Φ' (cubeSet g Y ∩ walkZone hD RW)) {f f' : LBond S → Mat}
    (hf : ∀ c, cm c ∈ cubeSet g Y ∩ walkZone hD RW → f c = f' c) : walkPot g ρ ω K Y Φ f = walkPot g ρ ω K Y Φ' f' :=
  tsum_congr fun ι => by
    have hX := dom_X_subset ι
    have hXz := Set.subset_inter hX (ω ι.1).X_sub_walkZone
    have h1 := hK.reads_last ι.1 Φ (hΦ.mono hX)
    rw [← hK.local_quad ι.1 Φ Φ' (hE.mono hXz), h1 f, h1 f']
    refine congrArg _ (funext fun c => ?_)
    show (if cm c ∈ _ then f c else 0) = if cm c ∈ _ then f' c else 0
    split_ifs with h
    · exact hf c (hXz (enl4_sub_X (ω ι.1) (ω ι.1).last_mem h))
    · rfl

include hRM hsep hδ

/-- The terms with the domain `Y` are summable at a quadruple which is admissible on `Y`. -/
theorem walkPot_summable {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (f : LBond S → Mat) :
    Summable fun ι : {ι // (ω ι).dom g ρ = Y} => K ι.1 Φ f := by
  have hbn := dataKind_isBlockNorm (N := N) S hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := S)
  exact ((cparam_block_bound_on hsep (hK.subtypeP fun ι => (ω ι).dom g ρ = Y) hbn hbn hsn hsn hδ
    (cf := fun _ => 1) (fun ι x x' => norm_one_le_exp hδ (ω ι.1) x x') (fun ι _ => hΦ.mono (dom_X_subset ι)) (X := Set.univ)
    (fun _ _ => Set.subset_univ _) fun _ _ => Set.subset_univ _).1 f).congr fun ι => one_smul ℂ _

/-- The value of a potential is the sum of the values of its terms. -/
theorem walkPot_hasSum {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (f : LBond S → Mat) (c : LBond S) :
    HasSum (fun ι : {ι // (ω ι).dom g ρ = Y} => K ι.1 Φ f c) (walkPot g ρ ω K Y Φ f c) :=
  Pi.hasSum.1 (walkPot_summable hK hRM hsep hδ hΦ f).hasSum c

/-- The potential vanishes at the bonds which do not start in `Y`. -/
theorem walkPot_eq_zero {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (f : LBond S → Mat) {c : LBond S}
    (hc : cm c ∉ cubeSet g Y ∩ walkZone hD RW) :
    walkPot g ρ ω K Y Φ f c = 0 := by
  refine (walkPot_hasSum hK hRM hsep hδ hΦ f c).unique (hasSum_zero.congr_fun fun ι => ?_)
  have h4 := hK.vanishes_first ι.1 Φ (hΦ.mono (dom_X_subset ι)) f (layerInitialCenter c)
    (by rw [layerInitialCenter_val S hRM c]; exact fun h => hc (Set.subset_inter (dom_X_subset ι) (ω ι.1).X_sub_walkZone (enl4_sub_X (ω ι.1) (ω ι.1).first_mem h)))
  exact norm_le_zero_iff.1 ((le_dataKind_blk S Φ.U (K ι.1 Φ f) rfl).trans h4.le)

/-- The potential vanishes at the bonds which have a point outside `Y` within the distance `ρ` of their first end. -/
theorem walkPot_eq_zero_of_near {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (f : LBond S → Mat) {c : LBond S}
    {x : Site (SequenceAverages.N0 S)} (hxc : Blocks.dinf x (cm c) ≤ ρ) (hx : x ∉ cubeSet g Y) : walkPot g ρ ω K Y Φ f c = 0 := by
  refine (walkPot_hasSum hK hRM hsep hδ hΦ f c).unique (hasSum_zero.congr_fun fun ι => ?_)
  have h4 := hK.vanishes_first ι.1 Φ (hΦ.mono (dom_X_subset ι)) f (layerInitialCenter c) (by
    rw [layerInitialCenter_val S hRM c]
    refine fun h => hx ?_
    have h5 : g.cubeOf x ∈ (ω ι.1).dom g ρ := RWalk.cubeOf_mem_plusCubes g ρ (enl4_sub_X (ω ι.1) (ω ι.1).first_mem h) hxc
    rwa [ι.2] at h5)
  exact norm_le_zero_iff.1 ((le_dataKind_blk S Φ.U (K ι.1 Φ f) rfl).trans h4.le)

/-- **The covariance** under the complex gauge transformations which map an admissible quadruple to an admissible one. -/
theorem walkPot_gauge {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : Admissible hD RW 𝔔 (cubeSet g Y) (Φ.gauge u)) (f : LBond S → Mat) (c : LBond S) :
    walkPot g ρ ω K Y (Φ.gauge u) (fun c => Ad (u (cm c)) (f c)) c = Ad (u (cm c)) (walkPot g ρ ω K Y Φ f c) := by
  have hbn := dataKind_isBlockNorm (N := N) S hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := S)
  have h := cparam_covariant hsep (hK.subtypeP fun ι => (ω ι).dom g ρ = Y) hbn hbn hsn hsn hδ (cf := fun _ => 1)
    (fun ι x x' => norm_one_le_exp hδ (ω ι.1) x x') (Y := cubeSet g Y) (fun ι _ => dom_X_subset ι) hΦ u hu hΦu f
  simp only [one_smul] at h
  exact congrFun h c

omit hsep in
/-- **The holomorphy** in the entries of the quadruple. -/
theorem walkPot_analyticAt (hloc : IsLocalDomains G 𝔔) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (f : LBond S → Mat) (c : LBond S) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (hv : ∀ w, LieCQuad G (v + φ w))
    (hadm : Admissible hD RW 𝔔 (cubeSet g Y) (Quad.move U v)) :
    AnalyticAt ℂ (fun w => walkPot g ρ ω K Y (Quad.move U (v + φ w)) f c) 0 := by
  have hbn := dataKind_isBlockNorm (N := N) S hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := S)
  have h := cparam_holo (κp := 1) (fun _ : RWalk hD RW => (∅ : Finset (Tor (ellT S.L S.mT)))) (hK.subtypeP fun ι => (ω ι).dom g ρ = Y) hbn hbn hsn
    hsn hδ hloc (fun s _ ι x x' => by
      have h1 : cellParam (fun _ : RWalk hD RW => (∅ : Finset (Tor (ellT S.L S.mT)))) s (ω ι.1) = 1 := Finset.prod_empty
      rw [h1]
      exact (norm_one_le_exp hδ (ω ι.1) x x').trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (Real.exp_pos _).le))
    ∅ (Y := cubeSet g Y) (fun ι _ => dom_X_subset ι) U (fun _ => 0) v f (0 : W →L[ℂ] _) φ (fun c => absurd c.2 (Finset.notMem_empty _)) hv hadm
  refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Matrix (Fin N) (Fin N) ℂ) c).analyticAt _).comp
    (h.congr (Filter.Eventually.of_forall fun w => tsum_congr fun ι => ?_))
  show (∏ c ∈ (∅ : Finset (Tor (ellT S.L S.mT))), _) • _ = _
  rw [Finset.prod_empty, one_smul]

/-- **The bound**: if the walks of the nonvanishing terms have the length `d_ω ≥ ℓ`, the values are at most
`N_𝒟Bc₁(½, δ)e^{45κ}e^{-δℓ/4}e^{-κd(Y)}` times a bound of the data on `Y`. -/
theorem norm_walkPot_le {n : ℕ} (hn : S.Ω (n + 1) = ∅) (hg : 4 * ((20 + 2 * RW) * sM S n + 2 * ρ * eta S.L S.k) < g.side * eta S.L S.k) {κ ℓ : ℝ} (hκ : 0 ≤ κ)
    (hδg : 2 ^ 14 * (3 * κ) * sp S.L S.k n ≤ δ / 2 * (g.side * eta S.L S.k))
    (hr1 : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlong : ∀ ι, (∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → K ι Φ = 0) ∨ ∀ y y', ℓ ≤ (ω ι).dist y y') {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) {f : LBond S → Mat}
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ c, cm c ∈ cubeSet g Y → ‖f c‖ ≤ t) (c : LBond S) :
    ‖walkPot g ρ ω K Y Φ f c‖ ≤ countND RW * B * (S.toContSeq).c1 (1 / 2) δ * Real.exp (45 * κ) * Real.exp (-(δ / 4 * ℓ)) *
      Real.exp (-(κ * g.linSize Y)) * t := by
  have hbn := dataKind_isBlockNorm (N := N) S hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := S)
  have hB := majorant_nonneg hK
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have hc1 := (c1_pos S (α := 1 / 2) (by norm_num) hδ).le
  have hR0 : 0 ≤ countND RW * B * (S.toContSeq).c1 (1 / 2) δ * Real.exp (45 * κ) * Real.exp (-(δ / 4 * ℓ)) *
      Real.exp (-(κ * g.linSize Y)) * t := by positivity
  by_cases hc : cm c ∈ cubeSet g Y
  swap
  · rw [walkPot_eq_zero hK hRM hsep hδ hΦ f fun h => hc h.1, norm_zero]; exact hR0
  -- the coefficients: zero for the terms which vanish
  set cf : {ι // (ω ι).dom g ρ = Y} → ℂ := fun ι => if K ι.1 Φ = 0 then 0 else 1 with hcf
  set E : ℝ := 45 * κ - δ / 4 * ℓ - κ * g.linSize Y with hE
  have hcfb : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * (E / 16)) * Real.exp (δ / 2 * (ω ι.1).dist y y') := fun ι y y' => by
    rw [hcf]
    by_cases h0 : K ι.1 Φ = 0
    · simp only [h0, ite_true, norm_zero]; positivity
    · have h1 := (ω ι.1).exp_linSize_le (g := g) (ρ := ρ) hn hg hκ (δ := δ / 2) (by linarith only [hδ]) hδg y y'
      rw [ι.2, ← Real.exp_add, Real.exp_le_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left (((hlong ι.1).resolve_left fun h => h0 (h Φ (hΦ.mono (dom_X_subset ι)))) y y') (show 0 ≤ δ / 4 by linarith only [hδ])
      simp only [h0, ite_false, norm_one]
      rw [← Real.exp_add, Real.one_le_exp_iff, hE]
      linarith only [h1, h2]
  obtain ⟨-, -, -, h2⟩ := cparam_block_bound_on hsep (hK.subtypeP fun ι => (ω ι).dom g ρ = Y) hbn hbn hsn hsn hδ hcfb
    (fun ι _ => hΦ.mono (dom_X_subset ι)) (X := cubeSet g Y)
    (fun ι _ => (enl4_sub_X (ω ι.1) (ω ι.1).first_mem).trans (dom_X_subset ι))
    (fun ι _ => (enl4_sub_X (ω ι.1) (ω ι.1).last_mem).trans (dom_X_subset ι))
  have e : ∑' ι : {ι // (ω ι).dom g ρ = Y}, cf ι • K ι.1 Φ f = walkPot g ρ ω K Y Φ f := tsum_congr fun ι => by
    rw [hcf]
    by_cases h0 : K ι.1 Φ = 0
    · simp only [h0, ite_true, zero_smul]; rfl
    · simp only [h0, ite_false, one_smul]
  have h3 := h2 f (layerInitialCenter c) (by rw [layerInitialCenter_val S hRM c]; exact hc)
  simp only at h3
  rw [e, zpow_zero, mul_one] at h3
  have h4 : ∑ y' : Bp S, Real.exp (-(δ / 2 * S.dF (layerInitialCenter c).1 y'.1)) ≤ (S.toContSeq).c1 (1 / 2) δ := by
    refine le_trans (le_of_eq ?_) (S.summation_fine (α := 1 / 2) (by norm_num) hδ hr1 (layerInitialCenter c).2)
    exact (Finset.sum_congr rfl fun y' _ => by rw [one_div, inv_mul_eq_div]).trans
      (Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq) fun x => Real.exp (-(1 / 2 * δ * S.dF (layerInitialCenter c).1 x)))
  have hc0 : 0 ≤ Real.exp (16 * (E / 16)) * countND RW * B := by positivity
  refine (le_dataKind_blk S Φ.U _ rfl).trans (h3.trans (le_trans (mul_le_mul_of_nonneg_left (c := (S.toContSeq).c1 (1 / 2) δ * t) ?_ hc0) (le_of_eq ?_)))
  · refine (Finset.sum_le_sum fun y' hy' => mul_le_mul_of_nonneg_left (dataKind_blk_le S Φ.U f y' (a := t) (fun c' hc' => ht c' ?_) ht0)
      (Real.exp_pos _).le).trans ?_
    · have h5 := (Finset.mem_filter.1 hy').2
      rw [← hc', layerInitialCenter_val S hRM c'] at h5
      exact h5
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le).trans h4) ht0
  · rw [show Real.exp (16 * (E / 16)) = Real.exp (45 * κ) * Real.exp (-(δ / 4 * ℓ)) * Real.exp (-(κ * g.linSize Y)) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hE]; ring]
    ring

/-- The potential is linear in the data. -/
theorem walkPot_add_smul {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) (a : ℂ) (f f' : LBond S → Mat) :
    walkPot g ρ ω K Y Φ (a • f + f') = a • walkPot g ρ ω K Y Φ f + walkPot g ρ ω K Y Φ f' := by
  have h := ((walkPot_summable (ρ := ρ) hK hRM hsep hδ hΦ f).hasSum.const_smul a).add (walkPot_summable (ρ := ρ) hK hRM hsep hδ hΦ f').hasSum
  exact (h.congr_fun fun ι => by rw [map_add, map_smul]).tsum_eq

/-- The potential is Hermitean if its terms are. -/
theorem walkPot_herm {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (cubeSet g Y) Φ) {f : LBond S → Mat} {c : LBond S}
    (h : ∀ ι, (K ι Φ f c)ᴴ = K ι Φ f c) : (walkPot g ρ ω K Y Φ f c)ᴴ = walkPot g ρ ω K Y Φ f c := by
  have hs := walkPot_hasSum (ρ := ρ) hK hRM hsep hδ hΦ f c
  exact (hs.matrix_conjTranspose.congr_fun fun ι => (h ι.1).symm).unique hs

end

omit [NeZero N] in
/-- The potential vanishes unless `Y` is connected. -/
theorem walkPot_of_not_isConn {Y : Finset g.Idx} (hY : ¬ IsConn Y) (Φ : Quad S N) (f : LBond S → Mat) : walkPot g ρ ω K Y Φ f = 0 := by
  have : IsEmpty {ι // (ω ι).dom g ρ = Y} := ⟨fun ι => hY (ι.2 ▸ (ω ι.1).isConn_dom)⟩
  exact tsum_empty

omit [NeZero N] in
/-- **The potentials of an expansion** add up to its sum. -/
theorem sum_walkPot {Φ : Quad S N} {f a : LBond S → Mat} (h : HasSum (fun ι => K ι Φ f) a) : ∑ Y : Finset g.Idx, walkPot g ρ ω K Y Φ f = a :=
  (hasSum_fintype _).unique (h.tsum_fiberwise fun ι => (ω ι).dom g ρ)

end CoreLean.WalkFamilies

end
