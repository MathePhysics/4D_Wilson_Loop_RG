module

public import CoreLean.LAConsGoodBg
public import CoreLean.LAConsZero
public import CoreLean.LAHatCells
public import CoreLean.LATermMap

@[expose] public section

/-! # The constituents of the first two kinds in `Y` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "the constituents of the first two kinds and their functions
correspond". The constituents of the first two kinds of `def:constituents` with centres in `Y` are the pairs
`(τ, □)` of `consK12` with `ζ_□` not vanishing on the set of `τ` (`ConsLive`) and `Ŝ_τ ⊂ Y` (`F12`). The domain `Y` is
a set of centres of cubes of `π_n` with the properties of the region (`YRegion`): its centres are deep in `X̂`, and the
points within `3Ma_n` of them, and of their images, are at the distance at least `10Ma_n` from the complements of
`Ω_{n+1}`, `Ω'_{n+1}` (the margin of `Λ` in `𝒪` of the proposition, for `Y^∼ ⊂ Λ`). For a constituent `(τ, □)` of
`F12`, its image `consMap(τ, □) = (termMap τ, gidxMap □)` lies in `F12'` and its centre is the image of the centre
(`consMap_fwd`): the term by `triple_facts`, `pair_facts`; `ζ_{gidxMap □}` at the image of a site where `ζ_□ ≠ 0` by
`deepCube_of_zeta` and `gidxMap_zeta`; the centres by `hatCells_map`.
* `YRegion`, `F12`, `mem_consK12`, `consMap_fwd`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **The properties of the domain `Y`** (see the module documentation). -/
structure YRegion (G : WGrid) (Y : Finset (Tor (ellT G.T.L G.T.mT))) : Prop where
  lat : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)
  deep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 13 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
    ofs (crd G.T 0 c) w ∈ G.X
  marg : ∀ c ∈ Y, ∀ y : Tor (ellT G.T.L G.T.mT), ‖y - c‖ ≤ 3 * stepSide G.S G.n →
    ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (G.n + 1) → 10 * stepSide G.S G.n ≤ ‖y - w‖
  marg' : ∀ c ∈ Y, ∀ y : Tor (ellT G.T'.L G.T'.mT), ‖y - G.cellMap c‖ ≤ 3 * stepSide G.S' G.n →
    ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (G.n + 1) → 10 * stepSide G.S' G.n ≤ ‖y - w‖
  half : stepSide G.S G.n < ellT G.T.L G.T.mT / 2
  half' : stepSide G.S G.n < ellT G.T'.L G.T'.mT / 2

/-- **The constituents of the first two kinds with centres in `Y`.** -/
def F12 (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k) (OD : OldTermData S n)
    (T : Finset (OldTerm S)) (Y : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))) :
    Finset (ConsIdx S n) :=
  ((consK12 OD T).filter (ConsLive S n)).filter fun k => consCc S n mw hmw' hC hmn k ⊆ Y

/-- The pairs of `consK12`. -/
lemma mem_consK12 {S : SeqDom} {n : ℕ} (OD : OldTermData S n) (T : Finset (OldTerm S)) (τ : OldTerm S)
    (i : GIdx S n) : (Sum.inl (τ, i) : ConsIdx S n) ∈ consK12 OD T ↔ τ ∈ T ∧ ¬ TreatedByBox S OD τ := by
  unfold consK12
  simp only [Finset.mem_map, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true,
    Function.Embedding.inl_apply, Sum.inl.injEq, Prod.exists]
  constructor
  · rintro ⟨τ', i', h, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
    exact h
  · intro h
    exact ⟨τ, i, h, rfl⟩

lemma not_inr_mem_consK12 {S : SeqDom} {n : ℕ} (OD : OldTermData S n) (T : Finset (OldTerm S))
    (c : Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) :
    (Sum.inr c : ConsIdx S n) ∉ consK12 OD T := by
  unfold consK12
  simp


variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The image of a constituent of the first two kinds with centre in `Y`** (see the module documentation). -/
theorem consMap_fwd (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD') {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y) :
    consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k ∈ F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap) ∧
      consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k) =
        (consCc G.S G.n G.mw G.hmw G.hC hab k).image G.cellMap := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hsm2 : 2 * (P : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsm2' : 2 * (P : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hsm', hP0]
  obtain ⟨⟨hk12, hlive⟩, hcc⟩ := Finset.mem_filter.1 hk |>.imp_left Finset.mem_filter.1
  rcases k with ⟨τ, i⟩ | c
  swap
  · exact absurd hk12 (not_inr_mem_consK12 OD T c)
  obtain ⟨hτT, hntb⟩ := (mem_consK12 OD T τ i).1 hk12
  have hτ := (hT τ).1 hτT
  -- the deep sites and the cubes of the partition
  have hlive' : ∀ x : Site (SequenceAverages.N0 G.T),
      (∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) → ofs x w ∈ G.X) → zetaSite (S := G.S) (n := G.n) i x ≠ 0 →
      zetaSite (S := G.S') (n := G.n) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) (G.τ.map x) ≠ 0 := by
    intro x hd hζ
    have hd11 : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * (P : ℤ)) → ofs x w ∈ G.X :=
      fun w hw => hd w fun ν => (hw ν).trans (by linarith only [hP0])
    have hi : ∀ m kk hkk, i = some ⟨m, ⟨kk, hkk⟩⟩ → DeepCube G m kk := by
      rintro m kk hkk rfl
      exact deepCube_of_zeta hd11 m kk hkk hζ
    rw [gidxMap_zeta hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hd11 i hi]
    exact hζ
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · -- a term of the first kind
    have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab X ⊆ Y := hcc
    obtain ⟨hM', hTr, hfine, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg
      hR.marg' hR.half hR.half' OD OD' hNt hτ hcc0
    have hcc' : hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (G.domMap j X) =
        (hatCells G.S G.n G.mw G.hmw G.hC hab X).image G.cellMap :=
      hatCells_map hmM hvd hdN hdN' hsm2 hsm2' hab hmn' hfine
        fun x hx w hw => hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP0])
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_consK12 OD' T' _ _).2 ⟨(hT' _).2 hM',
      fun h => hntb (hTr.1 h)⟩, ?_⟩, ?_⟩, hcc'⟩
    · obtain ⟨x, hxX, hζ⟩ := hlive
      refine ⟨G.τ.map x, ?_, hlive' x (hdeep x hxX) hζ⟩
      show G.τ.map x ∈ fineSet G.T' (G.domMap j X)
      rw [← hfine]; exact ⟨x, hxX, rfl⟩
    · show hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (G.domMap j X) ⊆ Y.image G.cellMap
      rw [hcc']; exact Finset.image_subset_image hcc0
  · -- an action term
    have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab (actCube G.S j z) ⊆ Y := hcc
    obtain ⟨hM', hTr, hfine, hdeep⟩ := pair_facts hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
      hR.half hR.half' OD OD' hNt hτ hcc0
    have hcc' : hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (actCube G.S' j (G.τ.map z)) =
        (hatCells G.S G.n G.mw G.hmw G.hC hab (actCube G.S j z)).image G.cellMap :=
      hatCells_map hmM hvd hdN hdN' hsm2 hsm2' hab hmn' hfine
        fun x hx w hw => hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP0])
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_consK12 OD' T' _ _).2 ⟨(hT' _).2 hM',
      fun h => hntb (hTr.1 h)⟩, ?_⟩, ?_⟩, hcc'⟩
    · obtain ⟨x, hxX, hζ⟩ := hlive
      have hxf : x ∈ fineSet G.T (actCube G.S j z) := ⟨x, hxX, rfl⟩
      refine ⟨G.τ.map x, ?_, hlive' x (hdeep x hxf) hζ⟩
      have h : G.τ.map x ∈ fineSet G.T' (actCube G.S' j (G.τ.map z)) := by rw [← hfine]; exact ⟨x, hxf, rfl⟩
      have h' : fineSet G.T' (actCube G.S' j (G.τ.map z)) = DirectAction.cubeX G.T'.L j (G.τ.map z) :=
        fineSet_actCube G.S' j (G.τ.map z)
      rw [h'] at h
      exact h
    · show hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (actCube G.S' j (G.τ.map z)) ⊆ Y.image G.cellMap
      rw [hcc']; exact Finset.image_subset_image hcc0


/-- The centres of a union of cells of `π'_j` are its centres. -/
lemma centres_cubes' {j : ℕ} (hmj' : G.S.mM + j ≤ G.T'.mT + G.T'.k) {D : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hD : D ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j)) :
    {c | c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) ∧
      cell (piSide (S := G.T') G.S.mM j) c ⊆ ⋃ c ∈ D, cell (piSide (S := G.T') G.S.mM j) c} = D := by
  ext c
  constructor
  · rintro ⟨hcL, hsub⟩
    have hself : G.T'.ef (crd G.T' 0 c) ∈ cell (piSide (S := G.T') G.S.mM j) c := by
      rw [latPt_spec G.T' hcL, mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos _ _) two_pos).le
    obtain ⟨c', hc'D, hc'⟩ := Set.mem_iUnion₂.1 (hsub hself)
    rw [cell_unique hmj' hcL (hD hc'D) hself hc']
    exact hc'D
  · intro hc
    exact ⟨hD hc, Set.subset_biUnion_of_mem (u := fun c' => cell (piSide (S := G.T') G.S.mM j) c') hc⟩

/-- **`domMap` is injective on the unions of good cells.** -/
lemma domMap_inj {j : ℕ} (hvdj : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdNj : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T) (hdNj' : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T')
    (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) (hmj' : G.S.mM + j ≤ G.T'.mT + G.T'.k)
    {C₁ C₂ : Set (Tor (ellT G.T.L G.T.mT))}
    (hC₁ : C₁ ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hg₁ : ∀ c ∈ C₁, crd G.T 0 c ∈ G.X)
    (hC₂ : C₂ ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hg₂ : ∀ c ∈ C₂, crd G.T 0 c ∈ G.X)
    (e : G.domMap j (⋃ c ∈ C₁, cell (piSide (S := G.T) G.S.mM j) c) =
      G.domMap j (⋃ c ∈ C₂, cell (piSide (S := G.T) G.S.mM j) c)) :
    (⋃ c ∈ C₁, cell (piSide (S := G.T) G.S.mM j) c) = ⋃ c ∈ C₂, cell (piSide (S := G.T) G.S.mM j) c := by
  rw [domMap_cubes hmj hC₁, domMap_cubes hmj hC₂] at e
  have hL : ∀ {C : Set (Tor (ellT G.T.L G.T.mT))}, C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) →
      (∀ c ∈ C, crd G.T 0 c ∈ G.X) → G.cellMap '' C ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) :=
    fun hC hg => by rintro _ ⟨c, hc, rfl⟩; exact G.cellMap_lat hvdj hdNj hdNj' (hC hc) (hg c hc)
  have e' : G.cellMap '' C₁ = G.cellMap '' C₂ := by
    rw [← centres_cubes' hmj' (hL hC₁ hg₁), ← centres_cubes' hmj' (hL hC₂ hg₂), e]
  have hgood : ∀ {C : Set (Tor (ellT G.T.L G.T.mT))}, C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) →
      (∀ c ∈ C, crd G.T 0 c ∈ G.X) → ∀ c ∈ C, GoodCell (G := G) c :=
    fun hC hg c hc => ⟨latPt_spec G.T (hC hc), hg c hc⟩
  have hC : C₁ = C₂ := by
    ext c
    constructor
    · intro hc
      obtain ⟨c', hc', e1⟩ := e' ▸ (Set.mem_image_of_mem G.cellMap hc)
      rw [← cellMap_inj_good (hgood hC₂ hg₂ c' hc') (hgood hC₁ hg₁ c hc) e1]; exact hc'
    · intro hc
      obtain ⟨c', hc', e1⟩ := e'.symm ▸ (Set.mem_image_of_mem G.cellMap hc)
      rw [← cellMap_inj_good (hgood hC₁ hg₁ c' hc') (hgood hC₂ hg₂ c hc) e1]; exact hc'
  rw [hC]

include hmM hvd hdN hdN' hMs hMs' hsm hsm' in
/-- **`gidxMap` is injective on `∅` and the deep cubes.** -/
lemma gidxMap_inj {i₁ i₂ : GIdx G.S G.n} (h₁ : ∀ m k hk, i₁ = some ⟨m, ⟨k, hk⟩⟩ → DeepCube G m k)
    (h₂ : ∀ m k hk, i₂ = some ⟨m, ⟨k, hk⟩⟩ → DeepCube G m k)
    (e : gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i₁ = gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i₂) :
    i₁ = i₂ := by
  rcases i₁ with _ | ⟨m₁, ⟨k₁, hk₁⟩⟩ <;> rcases i₂ with _ | ⟨m₂, ⟨k₂, hk₂⟩⟩
  · rfl
  · have d₂ := h₂ m₂ k₂ hk₂ rfl
    simp only [gidxMap, dif_pos d₂] at e
    exact absurd e (by simp)
  · have d₁ := h₁ m₁ k₁ hk₁ rfl
    simp only [gidxMap, dif_pos d₁] at e
    exact absurd e (by simp)
  · have d₁ := h₁ m₁ k₁ hk₁ rfl
    have d₂ := h₂ m₂ k₂ hk₂ rfl
    simp only [gidxMap, dif_pos d₁, dif_pos d₂, Option.some.injEq, Sigma.mk.inj_iff] at e
    obtain ⟨rfl, he⟩ := e
    have he' := congrArg Subtype.val (eq_of_heq he)
    have hm' : (m₁ : ℕ) ≤ G.S'.k := by have := G.hjk; rw [G.hk]; have := m₁.2; omega
    have hkX : ∀ {k : Fin 4 → Fin (stepQ G.S m₁)}, DeepCube G m₁ k → crd G.T 0 (kPt G.S m₁ k) ∈ G.X := fun h => by
      have := h 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
      rwa [GridMaps.ofs_zero] at this
    have hpm := pow_scale_le_n (G := G) (Nat.lt_succ_iff.1 m₁.2)
    have hvdm : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + (m₁ : ℕ)) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
      (Int.natCast_dvd_natCast.2 hpm.1).trans (hvd h μ)
    have e1 : G.cellMap (kPt G.S m₁ k₁) = G.cellMap (kPt G.S m₁ k₂) := by
      rw [← kPt_imgIdx hmM hvdm (hpm.1.trans hdN) (hpm.1.trans hdN') hm' k₁ (hkX d₁),
        ← kPt_imgIdx hmM hvdm (hpm.1.trans hdN) (hpm.1.trans hdN') hm' k₂ (hkX d₂)]
      exact congrArg (kPt G.S' m₁) he'
    have e2 := cellMap_inj_good (G := G) ⟨latPt_spec G.T (kPt_lat_pi k₁), hkX d₁⟩
      ⟨latPt_spec G.T (kPt_lat_pi k₂), hkX d₂⟩ e1
    have hm : (m₁ : ℕ) ≤ G.S.k := by have := G.hjk; have := m₁.2; omega
    have e3 : k₁ = k₂ := stepIdx_unique G.S hm k₁ k₂ fun ν => congrFun e2 ν
    subst e3
    rfl


include hmM hvd hdN hdN' hab hab' hsm hsm' in
/-- **The data of a constituent of `F12` are good**: the index is `∅` or a deep cube; for a term of the first kind its
domain is a union of cubes with centres in `X̂` and its base point is a good cell; for an action term its base site
lies in `X̂`. -/
theorem f12_good {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt) (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    {τ : OldTerm G.S} {i : GIdx G.S G.n} (hk : (Sum.inl (τ, i) : ConsIdx G.S G.n) ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y) :
    (∀ m kk hkk, i = some ⟨m, ⟨kk, hkk⟩⟩ → DeepCube G m kk) ∧
      (∀ j X z, τ = OldTerm.triple j X z → ∃ C : Set (Tor (ellT G.T.L G.T.mT)),
        C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧
        X = (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) ∧ (∀ c ∈ C, crd G.T 0 c ∈ G.X) ∧
        GoodCell (G := G) z) ∧
      (∀ j z, τ = OldTerm.pair j z → z ∈ G.X) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  obtain ⟨⟨hk12, hlive⟩, hcc⟩ := Finset.mem_filter.1 hk |>.imp_left Finset.mem_filter.1
  obtain ⟨hτT, -⟩ := (mem_consK12 OD T τ i).1 hk12
  have hτ := (hT τ).1 hτT
  have h0 : ∀ {x : Site (SequenceAverages.N0 G.T)},
      (∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) → ofs x w ∈ G.X) → x ∈ G.X := fun h => by
    have := h 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have hdc : ∀ {x : Site (SequenceAverages.N0 G.T)},
      (∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) → ofs x w ∈ G.X) → zetaSite (S := G.S) (n := G.n) i x ≠ 0 →
      ∀ m kk hkk, i = some ⟨m, ⟨kk, hkk⟩⟩ → DeepCube G m kk := fun hd hζ => by
    rintro m kk hkk rfl
    exact deepCube_of_zeta (fun w hw => hd w fun ν => (hw ν).trans (by linarith only [hP0])) m kk hkk hζ
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab X ⊆ Y := hcc
    obtain ⟨-, -, -, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg
      hR.marg' hR.half hR.half' OD OD' hNt hτ hcc0
    obtain ⟨x, hxX, hζ⟩ := hlive
    refine ⟨hdc (hdeep x hxX) hζ, ?_, fun _ _ e => by cases e⟩
    rintro j' X' z' e
    obtain ⟨rfl, rfl, rfl⟩ := OldTerm.triple.inj e
    obtain ⟨-, -, hzZs, hloc, hzX, -⟩ := hτ
    obtain ⟨C₀, hCL₀, hXC₀, -⟩ := hloc
    set C : Set (Tor (ellT G.T.L G.T.mT)) := C₀ with hCdef
    have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := hCL₀
    have hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c := hXC₀
    refine ⟨C, hCL, hXC, fun c hc => ?_, ?_⟩
    · have e1 := latPt_spec G.T (m := G.S.mM) (n := j) (hCL hc)
      refine h0 (hdeep _ ?_)
      show G.T.ef (crd G.T 0 c) ∈ X
      rw [e1, hXC]
      refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
      rw [mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos _ _) two_pos).le
    · have hzT : z ∈ G.T.TL j := (OD.Zs_sub j hzZs).1
      have hz0 : G.T.ef (crd G.T 0 z) = z := by
        refine latPt_spec G.T (m := 0) (n := j) ?_
        rw [lat_piSide_eq, zero_add]; exact hzT
      exact ⟨hz0, h0 (hdeep _ (by show G.T.ef (crd G.T 0 z) ∈ X; rw [hz0]; exact hzX))⟩
  · have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab (actCube G.S j z) ⊆ Y := hcc
    obtain ⟨-, -, -, hdeep⟩ := pair_facts hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
      hR.half hR.half' OD OD' hNt hτ hcc0
    obtain ⟨x, hxX, hζ⟩ := hlive
    refine ⟨hdc (hdeep x ⟨x, hxX, rfl⟩) hζ, (fun _ _ _ e => by cases e), ?_⟩
    rintro j' z' e
    obtain ⟨rfl, rfl⟩ := OldTerm.pair.inj e
    have hzc : z ∈ DirectAction.cubeX G.T.L j z := fun μ => by
      rw [sub_self]; unfold Blocks.cd; simp
    exact h0 (hdeep z ⟨z, hzc, rfl⟩)

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' in
/-- **`consMap` is injective on `F12`.** -/
theorem consMap_inj {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt) (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    {k₁ k₂ : ConsIdx G.S G.n} (h₁ : k₁ ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (h₂ : k₂ ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (e : consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k₁ = consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k₂) :
    k₁ = k₂ := by
  have hin : ∀ {k}, k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y → ∃ τ i, k = Sum.inl (τ, i) := fun {k} hk => by
    rcases k with ⟨τ, i⟩ | c
    · exact ⟨τ, i, rfl⟩
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  obtain ⟨τ₁, i₁, rfl⟩ := hin h₁
  obtain ⟨τ₂, i₂, rfl⟩ := hin h₂
  obtain ⟨d₁, t₁, p₁⟩ := f12_good hmM hvd hdN hdN' hab hab' hsm hsm' hR OD OD' hNt T hT h₁
  obtain ⟨d₂, t₂, p₂⟩ := f12_good hmM hvd hdN hdN' hab hab' hsm hsm' hR OD OD' hNt T hT h₂
  simp only [consMap, Sum.inl.injEq, Prod.mk.injEq] at e
  obtain ⟨eτ, ei⟩ := e
  have hi : i₁ = i₂ := gidxMap_inj hmM hvd hdN hdN' hMs hMs' hsm hsm' d₁ d₂ ei
  subst hi
  congr 1
  congr 1
  rcases τ₁ with ⟨j₁, X₁, z₁⟩ | ⟨j₁, z₁⟩ <;> rcases τ₂ with ⟨j₂, X₂, z₂⟩ | ⟨j₂, z₂⟩
  · have eτ' : OldTerm.triple (S := G.S') j₁ (G.domMap j₁ X₁) (G.cellMap z₁) =
        OldTerm.triple (S := G.S') j₂ (G.domMap j₂ X₂) (G.cellMap z₂) := eτ
    obtain ⟨ej, eX, ez⟩ := OldTerm.triple.inj eτ'
    subst ej
    obtain ⟨C₁, hC₁, hX₁, hg₁, hz₁⟩ := t₁ j₁ X₁ z₁ rfl
    obtain ⟨C₂, hC₂, hX₂, hg₂, hz₂⟩ := t₂ j₁ X₂ z₂ rfl
    have hjn : j₁ ≤ G.n := by
      obtain ⟨⟨hk12, -⟩, -⟩ := Finset.mem_filter.1 h₁ |>.imp_left Finset.mem_filter.1
      exact ((hT _).1 ((mem_consK12 OD T _ _).1 hk12).1).2.1
    have hpj := pow_scale_le_n (G := G) hjn
    have hX : X₁ = X₂ := by
      rw [hX₁, hX₂]
      refine domMap_inj (fun h μ => (Int.natCast_dvd_natCast.2 hpj.1).trans (hvd h μ)) (hpj.1.trans hdN)
        (hpj.1.trans hdN') (by omega) (by omega) hC₁ hg₁ hC₂ hg₂ ?_
      rw [← hX₁, ← hX₂]; exact eX
    rw [hX, cellMap_inj_good hz₁ hz₂ ez]
  · exact absurd eτ (by intro h; cases h)
  · exact absurd eτ (by intro h; cases h)
  · have eτ' : OldTerm.pair (S := G.S') j₁ (G.τ.map z₁) = OldTerm.pair (S := G.S') j₂ (G.τ.map z₂) := eτ
    obtain ⟨ej, ez⟩ := OldTerm.pair.inj eτ'
    subst ej
    rw [G.τ.injOn (p₁ j₁ z₁ rfl) (p₂ j₁ z₂ rfl) ez]

end WGrid
end GridMaps
end CoreLean
