module

public import CoreLean.LAKCube3
public import CoreLean.LAKCube5

@[expose] public section

/-! # The contributing terms of `𝖪_□` are carried with their boxes

BALABAN_CORE.tex, `eq:cube-constituent` and the proof of `prop:localised-action`(ii): for a good cube `□` of the step
with `□̂₀ ⊂ Y`, a contributing term `τ` of `𝖪_□` (`KCond`) has its set in `□₀` (`set_near_corner`, `near_cube0`), so its
centre lies in `Y` and its image `termMap τ` lies in `𝒯'` and is treated by its box (`triple_facts`, `pair_facts`); the
set is a union of cells of the side `a ≤ s` about good points within `5s` of the corner (for an action term the single
cell of the side `2a_j` about `z`), so the fine sites of the box of the image are the images of those of the box
(`box_cells_map`), which lie in `X̂`; the function `ζ_□` is carried (`cubeStep_zeta_X`). Hence `termMap τ` is a
contributing term of `𝖪_{□'}` (`KCond_termMap`).
* `cube_hsm11`, `KCond_of_cells`, `KCond_triple`, `KCond_pair`, `KCond_termMap`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- `2·11P < N₀`. -/
lemma cube_hsm11 (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) :
    2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
  have := sixtyP_lt h10
  have h : 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by omega
  exact_mod_cast h

/-- The same in the second setting. -/
lemma cube_hsm11' (hmM : G.S'.mM = G.S.mM) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) :
    2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have := sixtyP_lt' hmM h10'
  have h : 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by omega
  exact_mod_cast h

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
  (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub in
/-- **A contributing term whose set and image set are unions of cells about good points near the corner is carried,
with its box**, if its image lies in `𝒯'` and is treated by its box. -/
theorem KCond_of_cells {τ : OldTerm G.S} (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ)
    {C : Set (Tor (ellT G.T.L G.T.mT))} {a : ℝ} (hCg : ∀ c ∈ C, GoodCell (G := G) c)
    (hCn : ∀ c ∈ C, ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n) (ha : 0 ≤ a)
    (has : a ≤ stepSide G.S G.n) (hX : τ.set = ⋃ c ∈ C, cell a c)
    (hX' : (G.termMap τ).set = ⋃ d ∈ G.cellMap '' C, cell a d) (hM' : (G.termMap τ).Mem OD')
    (hT' : TreatedByBox G.S' OD' (G.termMap τ)) :
    KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (G.termMap τ) ∧
      G.τ.map '' fineSet G.T (box G.S G.n τ) = fineSet G.T' (box G.S' G.n (G.termMap τ)) ∧
      ∀ x ∈ fineSet G.T (box G.S G.n τ), ∃ u : Fin 4 → ℤ,
        (∀ ν, |u ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧ x = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  have hd := deep_of_F3 hab hR k hsub
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  obtain ⟨hbox, hbn⟩ := box_cells_map hmM hR hvd hdN hdN' h10 h10' hab hab' k hsub hkX hCg hCn ha has
  have eb : box G.S G.n τ = Zl G.S (level G.S G.n (⋃ c ∈ C, cell a c)) (⋃ c ∈ C, cell a c) := by
    unfold box; rw [hX]; rfl
  have eb' : box G.S' G.n (G.termMap τ) =
      Zl G.S' (level G.S' G.n (⋃ d ∈ G.cellMap '' C, cell a d)) (⋃ d ∈ G.cellMap '' C, cell a d) := by
    unfold box; rw [hX']; rfl
  refine ⟨⟨hM', hT', ?_, ?_⟩, ?_, ?_⟩
  · have := hτ.2.2.1
    rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩ <;> exact (by rw [G.hk]; exact this)
  · obtain ⟨-, -, -, x₁, hx₁, hζ⟩ := hτ
    have hx₁' : x₁ ∈ fineSet G.T (Zl G.S (level G.S G.n (⋃ c ∈ C, cell a c)) (⋃ c ∈ C, cell a c)) := by
      have h := hx₁
      rw [eb] at h
      exact h
    obtain ⟨u, hu, hxu⟩ := hbn x₁ hx₁'
    have hx₁X : x₁ ∈ G.X := by rw [hxu]; exact hd u fun ν => (hu ν).trans (by linarith only [hP0])
    refine ⟨G.τ.map x₁, ?_, ?_⟩
    · have : G.τ.map x₁ ∈ G.τ.map '' fineSet G.T (Zl G.S (level G.S G.n (⋃ c ∈ C, cell a c)) (⋃ c ∈ C, cell a c)) :=
        ⟨x₁, hx₁', rfl⟩
      rw [hbox] at this
      rw [eb']
      exact this
    · rw [cubeStep_zeta_X hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hsub hkX hk hk' hx₁X]
      exact hζ
  · rw [eb, eb']; exact hbox
  · rw [eb]; exact hbn

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **A contributing term of the first kind is carried with its box.** -/
theorem KCond_triple {j : ℕ} {X : Set (Tor (ellT G.T.L G.T.mT))} {z : Tor (ellT G.T.L G.T.mT)}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ (OldTerm.triple (S := G.S) j X z)) :
    KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (G.termMap (OldTerm.triple (S := G.S) j X z)) ∧
      G.τ.map '' fineSet G.T (box G.S G.n (OldTerm.triple (S := G.S) j X z)) =
        fineSet G.T' (box G.S' G.n (G.termMap (OldTerm.triple (S := G.S) j X z))) ∧
      ∀ x ∈ fineSet G.T (box G.S G.n (OldTerm.triple (S := G.S) j X z)), ∃ u : Fin 4 → ℤ,
        (∀ ν, |u ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧ x = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hs := stepSide_pos G.S G.n
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hsP : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have hnear : ∀ x ∈ X, ‖x - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n := fun x hx => by
    have h := set_near_corner G.S OD k hk hτ x hx
    rw [← hz] at h
    exact h
  have hset0 : X ⊆ cube0 G.S G.n k := fun x hx => near_cube0 G.S hmk k (by
    have h := hnear x hx
    rw [hz] at h
    exact h.trans (by linarith only [hs]))
  have hMem := hτ.1
  obtain ⟨hj1, hjn, -, hloc, -, -⟩ := hMem
  obtain ⟨C₀, hCL₀, hXC₀, -⟩ := hloc
  set C : Set (Tor (ellT G.T.L G.T.mT)) := C₀ with hCdef
  have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := hCL₀
  have hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c := hXC₀
  have hhat := (hatCells_mono G.S G.n G.mw G.hmw G.hC hab hset0).trans hsub
  obtain ⟨hM', hTr, -, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ.1 hhat
  have hcen : ∀ c ∈ C, G.T.ef (crd G.T 0 c) = c ∧ G.T.ef (crd G.T 0 c) ∈ X := fun c hc => by
    have e := latPt_spec G.T (hCL hc)
    refine ⟨e, ?_⟩
    rw [e, hXC]
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_cell, sub_self, norm_zero]
    exact (div_pos (piSide_pos _ _) two_pos).le
  have hCg : ∀ c ∈ C, GoodCell (G := G) c := fun c hc => by
    refine ⟨(hcen c hc).1, ?_⟩
    have := hdeep _ (hcen c hc).2 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have hCn : ∀ c ∈ C, ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n := fun c hc => by
    have h := hnear _ (hcen c hc).2
    rw [(hcen c hc).1] at h
    exact h
  have has : piSide (S := G.T) G.S.mM j ≤ stepSide G.S G.n := by
    rw [hsP, WalkFamilies.piSide_eq]
    have := (pow_scale_le_n (G := G) hjn).2
    have h1 : ((G.S.L ^ (G.S.mM + j) : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h1 ha0.le
  have hmj : G.S.mM + j ≤ G.T.mT + G.T.k := by omega
  have hX' : (G.termMap (OldTerm.triple (S := G.S) j X z)).set =
      ⋃ d ∈ G.cellMap '' C, cell (piSide (S := G.T) G.S.mM j) d := by
    show G.domMap j X = _
    rw [hXC, domMap_cubes hmj hCL, piSide_corr]
  exact KCond_of_cells hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hτ hCg hCn
    (piSide_pos _ _).le has hXC hX' hM' (hTr.2 hτ.2.1)

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **A contributing action term is carried with its box.** -/
theorem KCond_pair {j : ℕ} {z : Site (SequenceAverages.N0 G.T)}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ (OldTerm.pair (S := G.S) j z)) :
    KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (G.termMap (OldTerm.pair (S := G.S) j z)) ∧
      G.τ.map '' fineSet G.T (box G.S G.n (OldTerm.pair (S := G.S) j z)) =
        fineSet G.T' (box G.S' G.n (G.termMap (OldTerm.pair (S := G.S) j z))) ∧
      ∀ x ∈ fineSet G.T (box G.S G.n (OldTerm.pair (S := G.S) j z)), ∃ u : Fin 4 → ℤ,
        (∀ ν, |u ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧ x = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hs := stepSide_pos G.S G.n
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hsP : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have hMem := hτ.1
  obtain ⟨hj1, hjn, -, -⟩ := hMem
  have hspj : sp G.S.L G.S.k j = ((G.S.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    have e := WalkFamilies.sp_eq_a0 (S := G.S) j
    push_cast at e ⊢
    exact e
  have hsp0 : 0 < sp G.S.L G.S.k j := by
    rw [hspj]; exact mul_pos (Nat.cast_pos.2 (pow_pos G.S.Lpos _)) ha0
  set a : ℝ := 2 * sp G.S.L G.S.k j with hadef
  have hzc : G.S.ef z ∈ (OldTerm.pair (S := G.S) j z).set := by
    show G.S.ef z ∈ cell (2 * sp G.S.L G.S.k j) (G.S.ef z)
    exact mem_cell.2 (by rw [sub_self, norm_zero]; linarith only [hsp0])
  have hzS := set_near_corner G.S OD k hk hτ _ hzc
  have hzn : ‖G.T.ef z - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n := by
    have h := hzS
    rw [← hz] at h
    exact h
  have hLj : 2 * (G.S.L ^ j + 1) ≤ P := by
    have h1 := G.hMw
    have h2 : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
    have h3 : G.S.L ^ j ≤ G.S.L ^ G.n := Nat.pow_le_pow_right G.S.Lpos hjn
    have h4 : 1 ≤ G.S.L ^ j := Nat.one_le_pow _ _ G.S.Lpos
    have h5 : 80 ≤ G.S.L ^ G.S.mM := by have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos; omega
    have h6 : 80 * G.S.L ^ G.n ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul_right _ h5
    rw [hP, h2]; omega
  -- the cube of the action lies in `□₀`
  have hact : actCube G.S j z ⊆ cube0 G.S G.n k := by
    rintro _ ⟨w, hw, rfl⟩
    refine near_cube0 G.S hmk k ?_
    have hdw : Blocks.dinf w z ≤ G.S.L ^ j + 1 := Finset.sup_le fun μ _ => hw μ
    have hsPS : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.S := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
    have ha0S := CoreLean.SequenceAverages.a0_pos G.S
    have h1 : ‖G.S.ef w - G.S.ef z‖ ≤ ((G.S.L ^ j + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S := by
      exact (le_of_eq (norm_ef_sub (S := G.S) w z)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdw) ha0S.le)
    have h2 : ((G.S.L ^ j + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.S ≤ stepSide G.S G.n / 2 := by
      rw [hsPS]
      have : (2 * ((G.S.L ^ j + 1 : ℕ) : ℝ)) ≤ (P : ℝ) := by exact_mod_cast hLj
      have h' := mul_le_mul_of_nonneg_right this ha0S.le
      linarith only [h']
    have e : G.S.ef w - kPt G.S G.n k = (G.S.ef w - G.S.ef z) + (G.S.ef z - kPt G.S G.n k) := by abel
    rw [e]
    have t := norm_add_le (G.S.ef w - G.S.ef z) (G.S.ef z - kPt G.S G.n k)
    linarith only [t, h1, h2, hzS]
  have hhat := (hatCells_mono G.S G.n G.mw G.hmw G.hC hab hact).trans hsub
  obtain ⟨hM', hTr, -, hdeep⟩ := pair_facts hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ.1 hhat
  have hzX : z ∈ G.X := by
    have hzc' : z ∈ DirectAction.cubeX G.T.L j z := fun μ => by rw [sub_self]; unfold Blocks.cd; simp
    have hzf : z ∈ fineSet G.T (actCube G.S j z) := ⟨z, hzc', rfl⟩
    have := hdeep z hzf 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have hCg : ∀ c ∈ ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), GoodCell (G := G) c := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨by rw [crd_ef0], by rw [crd_ef0]; exact hzX⟩
  have hCn : ∀ c ∈ ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))),
      ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact hzn
  have has : a ≤ stepSide G.S G.n := by
    rw [hadef, hsP, hspj]
    have : (2 * ((G.S.L ^ j : ℕ) : ℝ)) ≤ (P : ℝ) := by
      have : 2 * G.S.L ^ j ≤ P := by omega
      exact_mod_cast this
    have h' := mul_le_mul_of_nonneg_right this ha0.le
    linarith only [h']
  have hX : (OldTerm.pair (S := G.S) j z).set = ⋃ c ∈ ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), cell a c := by
    rw [Set.biUnion_singleton]; rfl
  have hX' : (G.termMap (OldTerm.pair (S := G.S) j z)).set =
      ⋃ d ∈ G.cellMap '' ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), cell a d := by
    rw [Set.image_singleton, Set.biUnion_singleton]
    show cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef (G.τ.map z)) = cell a (G.cellMap (G.T.ef z))
    have e1 : G.cellMap (G.T.ef z) = G.T'.ef (G.τ.map z) := by unfold cellMap; rw [crd_ef0]
    have hsp' : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
    rw [e1, hadef, hsp']
    rfl
  exact KCond_of_cells hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hτ hCg hCn
    (by rw [hadef]; linarith only [hsp0]) has hX hX' hM' (hTr.2 hτ.2.1)

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **A contributing term is carried to a contributing term of the image cube, with its box** (see the module
documentation). -/
theorem KCond_termMap {τ : OldTerm G.S} (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) :
    KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (G.termMap τ) ∧
      G.τ.map '' fineSet G.T (box G.S G.n τ) = fineSet G.T' (box G.S' G.n (G.termMap τ)) ∧
      ∀ x ∈ fineSet G.T (box G.S G.n τ), ∃ u : Fin 4 → ℤ,
        (∀ ν, |u ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧ x = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · exact KCond_triple hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ
  · exact KCond_pair hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ

end WGrid
end GridMaps
end CoreLean
