module

public import CoreLean.LAKCube6

@[expose] public section

/-! # The geometry of the box of a contributing term of `𝖪_□`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: the hypotheses of
`boxInt_map_full_*` on the boxes `Z = Z_τ` and `Z' = Z_{τ'}` of a contributing term `τ` and its image `τ'`.
* In one setting: the box is a union of cubes of `π_{j−1}`, `j` the scale of the term (`box_cubeUnion`: `Zl_isCubeUnion`
  at `λ − 1 ≥ j` and `isCubeUnion_lower`); the set of the term lies at the distance `Ma_j/2` from its complement
  (`box_far_triple`: `Zl_far`; `box_far_pair`: `actSet_box_far`, since `j ≤ λ − 1`). The inner domain of a union `Z` of
  cubes of an odd side is the union `ballCubes` of the cubes of `π^{M₁}_0` whose fine ball of the radius
  `⌊L^{m₁}/2⌋ + (21 + 5R₁)L^{m₁}` lies in `Z` (`inner_eq_ballCubes`, from `cond_le_iff` and `far_iff_setDist`).
* Under the grid map (`box_sites`): the fine sites of `Z` lie within `8P` of the corner, so the boxes of the radius `4P`
  about them lie in `X̂`, and those of `Z'` are their images (`KCond_termMap`). Hence the minimal domains of `Z` and `Z'`
  correspond up to the order `j` (`box_minimal`, `minimal_geometry` at `a = m_M`, `m = j`), and so do the inner domains
  (`box_inner`, `ballCubes_map`).
* `far_iff_setDist`, `inner_eq_ballCubes`, `box_cubeUnion`, `box_far_triple`, `box_far_pair`, `box_sites`,
  `scale_facts`, `box_cubes`, `box_minimal`, `box_inner`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit

/-- **A set at the distance `r` from the complement of `W`, as a bound on `setDist`.** -/
lemma far_iff_setDist {p : ℝ} [Fact (0 < p)] {W B : Set (Tor p)} (hB : B.Nonempty) {r : ℝ} :
    (∀ x ∈ B, ∀ y ∉ W, r ≤ dist x y) ↔ (Wᶜ.Nonempty → r ≤ setDist Wᶜ B) := by
  constructor
  · intro h hne
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨x₀, hx₀⟩ := hB
    refine le_csInf ⟨_, y₀, hy₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, x, hx, rfl⟩
    rw [dist_comm]
    exact h x hx y hy
  · intro h x hx y hy
    have := h ⟨y, hy⟩
    rw [dist_comm]
    exact this.trans (setDist_le hy hx)

/-- **The inner domain of a union of cubes of an odd side is a union `ballCubes`** (see the module documentation). -/
theorem inner_eq_ballCubes (S : SeqDom) (m R₁ : ℕ) {hZ : ℕ} {C : Set (Tor (ellT S.L S.mT))}
    (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) :
    RetainedVariational.retainedSupportInner S m R₁ (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) =
      ballCubes S m 0 (S.L ^ m / 2 + (21 + 5 * R₁) * S.L ^ m)
        (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) := by
  set W := cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C with hWdef
  set s : ℝ := ((2 * (S.L ^ m / 2) + 1 : ℕ) : ℝ) * SequenceAverages.a0 S with hsdef
  have ha := CoreLean.SequenceAverages.a0_pos S
  have hodd : 2 * (S.L ^ m / 2) + 1 = S.L ^ m := Nat.two_mul_div_two_add_one_of_odd S.L_odd.pow
  have e1 : (S.L : ℝ) ^ m * SequenceAverages.a0 S = s := by
    rw [hsdef, hodd]; push_cast; ring
  have e2 : piSide (S := S) m 0 = s := by
    have := piSide_odd (S := S) m 0
    rw [Nat.add_zero] at this
    exact this
  have hD1 : 1 ≤ (21 + 5 * R₁) * S.L ^ m := by
    have h1 := Nat.one_le_pow m S.L S.Lpos
    have h2 : 1 * S.L ^ m ≤ (21 + 5 * R₁) * S.L ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  have er : (21 + 5 * (R₁ : ℝ)) * s = (((21 + 5 * R₁) * S.L ^ m : ℕ) : ℝ) * SequenceAverages.a0 S := by
    rw [← e1]; push_cast; ring
  have key : ∀ c ∈ Lat (ellT S.L S.mT) s,
      (cell s c ⊆ W ∧ ∀ x ∈ cell s c, ∀ y ∉ W, (21 + 5 * (R₁ : ℝ)) * s ≤ dist x y) ↔
        ∀ y, Blocks.dinf y (crd S 0 c) ≤ S.L ^ m / 2 + (21 + 5 * R₁) * S.L ^ m → S.ef y ∈ W := by
    intro c hc
    rw [← cond_le_iff hC hc hD1]
    refine and_congr_right fun _ => ?_
    rw [er]
    exact far_iff_setDist ⟨c, mem_cell.2 (by rw [sub_self, norm_zero]; positivity)⟩
  ext x
  simp only [RetainedVariational.retainedSupportInner, ballCubes, cubesOf, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop, e1, e2]
  constructor
  · rintro ⟨c, ⟨hcL, h1, h2⟩, hx⟩
    exact ⟨c, ⟨hcL, (key c hcL).1 ⟨h1, h2⟩⟩, hx⟩
  · rintro ⟨c, ⟨hcL, h1⟩, hx⟩
    obtain ⟨h2, h3⟩ := (key c hcL).2 h1
    exact ⟨c, ⟨hcL, h2, h3⟩, hx⟩

/-- **The box of a term treated by its box is a union of cubes of `π_{j−1}`**, `j` its scale. -/
theorem box_cubeUnion (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (OD : OldTermData S n) {τ : OldTerm S}
    (hTr : TreatedByBox S OD τ) :
    IsCubeUnion S (gridSide S (S.L ^ S.mM) (τ.scale - 1)) (box S n τ) := by
  have hlvn := (level_spec (S := S) n τ.set).1
  have hlv := hTr.1
  exact isCubeUnion_lower S (n := level S n τ.set - 1) (by omega) (by omega) (Zl_isCubeUnion S _ τ.set)

/-- **The set of a term `(j, X, z)` treated by its box lies at the distance `Ma_j/2` from the complement of the box.** -/
theorem box_far_triple (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (OD : OldTermData S n) {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {z : Tor (ellT S.L S.mT)} (hM : (OldTerm.triple (S := S) j X z).Mem OD)
    (hTr : TreatedByBox S OD (OldTerm.triple (S := S) j X z)) :
    ∀ p ∈ X, ∀ w ∉ box S n (OldTerm.triple (S := S) j X z), gridSide S (S.L ^ S.mM) j / 2 ≤ dist p w := by
  have hlvn := (level_spec (S := S) n X).1
  have hlv : j + 1 + OD.Nt ≤ level S n X := hTr.1
  obtain ⟨-, -, -, hXl, -, -⟩ := hM
  intro p hp w hw
  by_contra hlt
  push Not at hlt
  have hmono := stepSide_le_of_le S (show j ≤ level S n X - 1 by omega)
  rw [← stepSide_eq_gridSide] at hlt
  exact hw (Zl_far S (show j ≤ level S n X - 1 by omega) (by omega) hXl hp (by linarith only [hlt, hmono]))

/-- **The set `X'_z` of an action term treated by its box lies at the distance `Ma_j/2` from the complement of the
box.** -/
theorem box_far_pair (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (hM6 : 6 ≤ S.L ^ S.mM) (OD : OldTermData S n) {j : ℕ}
    {z : Site (SequenceAverages.N0 S)} (hM : (OldTerm.pair (S := S) j z).Mem OD)
    (hTr : TreatedByBox S OD (OldTerm.pair (S := S) j z)) :
    ∀ p ∈ actSet S j z, ∀ w ∉ box S n (OldTerm.pair (S := S) j z), gridSide S (S.L ^ S.mM) j / 2 ≤ dist p w := by
  have hlvn := (level_spec (S := S) n (OldTerm.pair (S := S) j z).set).1
  have hlv : j + 1 + OD.Nt ≤ level S n (OldTerm.pair (S := S) j z).set := hTr.1
  obtain ⟨-, -, hzL, -⟩ := hM
  intro p hp w hw
  have h := actSet_box_far S (lv := level S n (OldTerm.pair (S := S) j z).set) (by omega) (by omega) hM6 hzL p hp w hw
  have hmono := stepSide_le_of_le S (show j ≤ level S n (OldTerm.pair (S := S) j z).set - 1 by omega)
  rw [← stepSide_eq_gridSide] at h
  rw [← stepSide_eq_gridSide]
  linarith only [h, hmono]

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Gg : GaugeGroup N}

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

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hkX hk' hNt in
/-- **The fine sites of the box of a contributing term**: they lie in `X̂` with their boxes of the radius `4P`, and those of
the box of the image term are their images. -/
theorem box_sites {τ : OldTerm G.S} (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) :
    G.T.ef ⁻¹' box G.S G.n τ ⊆ G.X ∧
      G.τ.map '' (G.T.ef ⁻¹' box G.S G.n τ) = G.T'.ef ⁻¹' box G.S' G.n (G.termMap τ) ∧
      ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ box G.S G.n τ → ∀ w : Fin 4 → ℤ,
        (∀ ν, |w ν| ≤ 4 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X := by
  obtain ⟨-, hbox, hbn⟩ := KCond_termMap hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD'
    hNt hτ
  have hd := deep_of_F3 hab hR k hsub
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hdeep : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ box G.S G.n τ → ∀ w : Fin 4 → ℤ,
      (∀ ν, |w ν| ≤ 4 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X := by
    intro x hx w hw
    obtain ⟨u, hu, hxu⟩ := hbn x hx
    rw [hxu, ofs_ofs]
    refine hd _ fun ν => ?_
    rw [Pi.add_apply]
    have t := abs_add_le (u ν) (w ν)
    linarith only [t, hu ν, hw ν]
  refine ⟨fun x hx => ?_, hbox, hdeep⟩
  have := hdeep x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
  rwa [GridMaps.ofs_zero] at this

/-- The scale of a term of `𝒯` lies in `[1, n]`, and the map of the terms keeps it. -/
lemma scale_facts {τ : OldTerm G.S} (hM : τ.Mem OD) :
    1 ≤ τ.scale ∧ τ.scale ≤ G.n ∧ (G.termMap τ).scale = τ.scale := by
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · exact ⟨hM.1, hM.2.1, rfl⟩
  · exact ⟨hM.1, hM.2.1, rfl⟩

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hkX hk' hNt in
/-- **The boxes of a contributing term and of its image as unions of cubes of `π_{j−1}` with corresponding fine
sites.** -/
theorem box_cubes {τ : OldTerm G.S} (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) :
    ∃ C : Set (Tor (ellT G.T.L G.T.mT)), C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM (τ.scale - 1)) ∧
      box G.S G.n τ = cubesOf G.T (piSide (S := G.T) G.S.mM (τ.scale - 1)) C ∧
    ∃ C' : Set (Tor (ellT G.T'.L G.T'.mT)), C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM (τ.scale - 1)) ∧
      box G.S' G.n (G.termMap τ) = cubesOf G.T' (piSide (S := G.T') G.S.mM (τ.scale - 1)) C' := by
  have hτ' := (KCond_termMap hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ).1
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  obtain ⟨-, -, hsc⟩ := scale_facts OD hτ.1
  obtain ⟨C, hC, hCe⟩ := box_cubeUnion G.S hmk OD hτ.2.1
  obtain ⟨C', hC', hCe'⟩ := box_cubeUnion G.S' hmk' OD' hτ'.2.1
  have hs : gridSide G.S (G.S.L ^ G.S.mM) (τ.scale - 1) = piSide (S := G.T) G.S.mM (τ.scale - 1) :=
    gridSide_eq_piSide (S := G.S) _ _
  have hs' : gridSide G.S' (G.S'.L ^ G.S'.mM) (τ.scale - 1) = piSide (S := G.T') G.S.mM (τ.scale - 1) :=
    gridSide_eq_piSideT' hmM _
  rw [hsc] at hC' hCe'
  refine ⟨C, fun c hc => ?_, ?_, C', fun c hc => ?_, ?_⟩
  · have := hC hc; rw [hs] at this; exact this
  · rw [hCe, hs]; rfl
  · have := hC' hc; rw [hs'] at this; exact this
  · rw [hCe', hs']; rfl

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hkX hk' hNt in
/-- **The minimal domains of the boxes of a contributing term and of its image correspond** up to the scale of the
term (`minimal_geometry`). -/
theorem box_minimal {hG : Gg.LieInput} (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT) {τ : OldTerm G.S}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) :
    (∀ i, 1 ≤ i → i ≤ τ.scale → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (box G.S' G.n (G.termMap τ)) i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (box G.S G.n τ) i)) ∧
    (∀ i, 1 ≤ i → i ≤ τ.scale → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (box G.S G.n τ) i ⊆ G.X) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  obtain ⟨hW, hWW, -⟩ := box_sites hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ
  obtain ⟨hj1, hjn, -⟩ := scale_facts OD hτ.1
  obtain ⟨C, hC, hCe, C', hC', hCe'⟩ :=
    box_cubes hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ
  set j := τ.scale with hjdef
  have hmc2 := mc_add_two_le Q
  have hm₁ := Q.m₁_le
  have hmcT := Q.mc_le
  have hk1 : G.n + 1 ≤ G.S.k := G.hjk
  have hk1' : G.n + 1 ≤ G.S'.k := by rw [G.hk]; exact hk1
  have h60 : 60 * P < SequenceAverages.N0 G.T := sixtyP_lt h10
  have h60' : 60 * P < SequenceAverages.N0 G.T' := sixtyP_lt' hmM h10'
  have hLpos := G.S.Lpos
  have hPj : G.S.L ^ (Q.mc + j) ≤ P := Nat.pow_le_pow_right hLpos (by omega)
  have hm1P : G.S.L ^ Q.P.m₁ ≤ P := Nat.pow_le_pow_right hLpos (by omega)
  have hsz : 2 * (G.S.L ^ (Q.mc + j) + 27 * G.S.L ^ (Q.mc + j) + G.S.L ^ Q.P.m₁ + 1) <
      SequenceAverages.N0 G.T := by
    have : 1 ≤ P := Nat.one_le_pow _ _ hLpos
    omega
  have hsz' : 2 * (G.S.L ^ (Q.mc + j) + 27 * G.S.L ^ (Q.mc + j) + G.S.L ^ Q.P.m₁ + 1) <
      SequenceAverages.N0 G.T' := by
    have : 1 ≤ P := Nat.one_le_pow _ _ hLpos
    omega
  have hvd' : G.τ.isId = false → ∀ μ, ((G.S.L ^ (Q.mc + j) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (by omega))).trans (hvd h μ)
  obtain ⟨hZ, hZe⟩ : Odd (G.S.L ^ (G.S.mM + (j - 1))) := G.S.L_odd.pow
  obtain ⟨hΩ, hΩX, -, -⟩ := G.minimal_geometry (m₁ := Q.P.m₁) (mc := Q.mc) (m := j) (R₂ := 0) (hZ := hZ)
    (a := G.S.mM) (show j ≤ G.T.k by show j ≤ G.S.k; omega) (show j ≤ G.T'.k by show j ≤ G.S'.k; omega) hmcT hmcS hj1
    (by omega) (by omega) hZe.symm (by show Q.mc + j ≤ G.S.mT + G.S.k; have := hab; omega)
    (by have := hab'; omega) hsz hsz' (by simp) G.S.mM_le (by rw [hmM.symm]; exact G.S'.mM_le) hvd' hC hC'
    (by rw [← hCe]; exact hW)
    (by rw [← hCe, ← hCe']; exact hWW.symm)
  rw [← hCe, ← hCe'] at hΩ
  rw [← hCe] at hΩX
  exact ⟨hΩ, hΩX⟩

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hkX hk' hNt in
/-- **The inner domains of the boxes of a contributing term and of its image correspond** (`inner_eq_ballCubes`,
`ballCubes_map`). -/
theorem box_inner {hG : Gg.LieInput} (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT) {τ : OldTerm G.S}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ) (hj : τ.scale ≤ G.S.k) (hj' : (G.termMap τ).scale ≤ G.S'.k) :
    G.T.ef ⁻¹' zoneΩ G.S Q (box G.S G.n τ) τ.scale hj ⊆ G.X ∧
      G.τ.map '' (G.T.ef ⁻¹' zoneΩ G.S Q (box G.S G.n τ) τ.scale hj) =
        G.T'.ef ⁻¹' zoneΩ G.S' (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n (G.termMap τ)) (G.termMap τ).scale hj' ∧
      G.T.ef ⁻¹' zoneΩ G.S Q (box G.S G.n τ) τ.scale hj ⊆ G.T.ef ⁻¹' box G.S G.n τ := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  obtain ⟨hW, hWW, -⟩ := box_sites hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ
  obtain ⟨C, hC, hCe, C', hC', hCe'⟩ :=
    box_cubes hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ
  have hsub0 : G.T.ef ⁻¹' zoneΩ G.S Q (box G.S G.n τ) τ.scale hj ⊆ G.T.ef ⁻¹' box G.S G.n τ :=
    fun _ hx => RetainedVariational.retained_support_inner_subset _ _ _ _ hx
  refine ⟨fun x hx => hW (hsub0 hx), ?_, hsub0⟩
  have hmc2 := mc_add_two_le Q
  have hm₁ := Q.m₁_le
  have hLpos := G.S.Lpos
  have h60 : 60 * P < SequenceAverages.N0 G.T := sixtyP_lt h10
  have h60' : 60 * P < SequenceAverages.N0 G.T' := sixtyP_lt' hmM h10'
  have hm1P : G.S.L ^ Q.P.m₁ ≤ P := Nat.pow_le_pow_right hLpos (by omega)
  have hsize := inner_size Q G.n
  -- the inner domains as unions `ballCubes`
  set R : ℕ := G.S.L ^ Q.P.m₁ / 2 + (21 + 5 * Q.P.R₁) * G.S.L ^ Q.P.m₁ with hRdef
  have hodd := piSide_odd (S := G.T) G.S.mM (τ.scale - 1)
  have hodd' := piSide_odd (S := G.T') G.S.mM (τ.scale - 1)
  rw [hodd] at hC hCe
  rw [hodd'] at hC' hCe'
  have eΩ : zoneΩ G.S Q (box G.S G.n τ) τ.scale hj = ballCubes G.T Q.P.m₁ 0 R (box G.S G.n τ) := by
    have e := inner_eq_ballCubes G.T Q.P.m₁ Q.P.R₁ hC
    rw [← hCe] at e
    exact e
  have eΩ' : zoneΩ G.S' (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n (G.termMap τ)) (G.termMap τ).scale hj' =
      ballCubes G.T' Q.P.m₁ 0 R (box G.S' G.n (G.termMap τ)) := by
    have e := inner_eq_ballCubes G.T' Q.P.m₁ Q.P.R₁ hC'
    rw [← hCe'] at e
    have eR : G.T'.L ^ Q.P.m₁ / 2 + (21 + 5 * Q.P.R₁) * G.T'.L ^ Q.P.m₁ = R := by
      rw [hRdef, show G.T'.L = G.S.L from G.hL]
    rw [eR] at e
    exact e
  rw [eΩ, eΩ']
  have hd : G.S.L ^ (Q.P.m₁ + 0) ∣ P := pow_dvd_pow _ (by omega)
  refine (G.ballCubes_map (a := Q.P.m₁) (b := 0) (R := R)
    (fun h μ => (Int.natCast_dvd_natCast.2 hd).trans (hvd h μ)) (hd.trans hdN) (hd.trans hdN')
    (by rw [hRdef, Nat.add_zero]; omega) (by rw [hRdef]; have := Nat.div_le_self (G.S.L ^ Q.P.m₁) 2; omega)
    (by rw [hRdef]; have := Nat.div_le_self (G.S.L ^ Q.P.m₁) 2; omega) hW hWW.symm).symm

end WGrid
end GridMaps
end CoreLean
