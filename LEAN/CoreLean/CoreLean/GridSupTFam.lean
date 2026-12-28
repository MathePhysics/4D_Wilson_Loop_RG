module

public import CoreLean.GridAdj

@[expose] public section

/-! # The family `fac·G'^T_ω𝒟'` under grid maps: the index bijection

A cube of `𝒟` is *good* if its `□̃⁹` lies in `X`; a cube of `𝒟'` if its `□̃⁹` lies in `τ(X)`. The cube map carries
good cubes to good cubes (`cm_good`), and `preC` inverts it on the good cubes (`preC_spec`, `preC_cm`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge RetainedUnit LatticePaths SmallFieldDecay CompressedInverse

namespace WGrid

variable (G : WGrid)

/-- A good cube of `𝒟`. -/
def Good (c : Cube G.T G.hM G.hR) : Prop := (toDomainsDirichlet _ G.hM G.hR G.hD).InD c ∧ enl c 9 ⊆ G.X

/-- A good cube of `𝒟'`. -/
def Good' (c' : Cube G.T' G.hM' G.hR') : Prop :=
  (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD c' ∧ enl c' 9 ⊆ G.τ.map '' G.X

/-- The level of a good cube is at most `n`. -/
lemma good_level {c : Cube G.T G.hM G.hR} (hc : G.Good c) : (c.1 : ℕ) ≤ G.n :=
  index_le_of_InD G.S G.mw G.hmw G.hC G.hD c hc.1

/-- **The image of a good cube is good.** -/
lemma cm_good {c : Cube G.T G.hM G.hR} (hc : G.Good c) : G.Good' (G.cm c) := by
  have h0 : enl c 0 ⊆ G.X := fun x hx => hc.2 (enl_mono c (by norm_num) hx)
  have hlev := G.good_level hc
  have hPn : G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hsm0 := G.hsm
  have hsm0' := G.hsm'
  refine ⟨(G.τ.inD_cubeMap_iff G.hk G.hL rfl G.hD G.hD' G.hcorr G.hDcorr c (by omega) h0
    (by show 2 * G.S.L ^ (G.mw + (c.1 : ℕ)) < _; omega) (by show 2 * G.S.L ^ (G.mw + (c.1 : ℕ)) < _; omega)).2 hc.1,
    fun y hy => ?_⟩
  have hsm : 4 * (9 + 1) * G.T.L ^ (G.T.mM + (c.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
    have := G.hsm40
    show 4 * (9 + 1) * G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
    omega
  obtain ⟨x, hx, rfl⟩ := G.τ.enl_image G.hk G.hL rfl c (by omega) 9 hc.2 hsm hy
  exact ⟨x, hc.2 hx, rfl⟩

end WGrid

namespace WGrid

variable (G : WGrid)

instance : Nonempty (Cube G.T G.hM G.hR) := ⟨⟨0, fun _ => 0⟩⟩

open Classical in
/-- **The preimage of a cube** of `𝒟'`: on the good cubes, the good cube whose image it is. -/
def preC (c' : Cube G.T' G.hM' G.hR') : Cube G.T G.hM G.hR :=
  if h : G.Good' c' then (G.pre_cube c' h.1 h.2).choose else Classical.arbitrary _

/-- `preC` inverts the cube map on the good cubes. -/
lemma preC_spec {c' : Cube G.T' G.hM' G.hR'} (h : G.Good' c') : G.cm (G.preC c') = c' ∧ G.Good (G.preC c') := by
  unfold preC
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨h1, h2, h3⟩ := (G.pre_cube c' h.1 h.2).choose_spec
  exact ⟨h1, h2, h3⟩

/-- The cube map is injective on the good cubes. -/
lemma cm_inj {c₁ c₂ : Cube G.T G.hM G.hR} (h₁ : G.Good c₁) (h₂ : G.Good c₂) (h : G.cm c₁ = G.cm c₂) : c₁ = c₂ :=
  G.τ.cubeMap_injOn G.hk G.hL rfl (by have := G.good_level h₁; omega) (by have := G.good_level h₂; omega)
    (h₁.2 (refSite_mem_enl c₁ 9)) (h₁.2 (ciSite_mem_enl c₁ 9)) (h₂.2 (refSite_mem_enl c₂ 9))
    (h₂.2 (ciSite_mem_enl c₂ 9)) h

/-- `preC` is a left inverse of the cube map on the good cubes. -/
lemma preC_cm {c : Cube G.T G.hM G.hR} (hc : G.Good c) : G.preC (G.cm c) = c :=
  G.cm_inj (G.preC_spec (G.cm_good hc)).2 hc (G.preC_spec (G.cm_good hc)).1

/-- **The adjacency of good cubes and of their images.** -/
lemma adj_cm_iff {c₁ c₂ : Cube G.T G.hM G.hR} (h₁ : G.Good c₁) (h₂ : G.Good c₂) :
    scalarDirichletAdjacent G.hM' G.hR' G.hD' (G.cm c₁) (G.cm c₂) ↔ scalarDirichletAdjacent G.hM G.hR G.hD c₁ c₂ :=
  G.τ.adjacent_map G.hk G.hL rfl G.hD G.hD' (by have := G.good_level h₁; omega)
    (by have := G.good_level h₂; omega) (h₁.2 (refSite_mem_enl c₁ 9)) (h₁.2 (ciSite_mem_enl c₁ 9))
    (h₂.2 (refSite_mem_enl c₂ 9)) (h₂.2 (ciSite_mem_enl c₂ 9)) (iff_of_true (G.cm_good h₁).1 h₁.1)
    (iff_of_true (G.cm_good h₂).1 h₂.1)

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The indices of the family: the chains of adjacent cubes of `𝒟`. -/
abbrev Ix : Type :=
  {w : Cube G.T G.hM G.hR × List (Cube G.T G.hM G.hR) // (toDomainsDirichlet _ G.hM G.hR G.hD).InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent G.hM G.hR G.hD) (w.1 :: w.2)}

/-- The indices of the second family. -/
abbrev Ix' : Type :=
  {w : Cube G.T' G.hM' G.hR' × List (Cube G.T' G.hM' G.hR') // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent G.hM' G.hR' G.hD') (w.1 :: w.2)}

/-- The reversed walks of the indices. -/
abbrev ω (RW : ℕ) (j : G.Ix) : RWalk G.hD RW := scalarWalkRev G.hD RW G.wideDom j.1.1 j.1.2 j.2.1 j.2.2

/-- The reversed walks of the second indices. -/
abbrev ω' (RW : ℕ) (j : G.Ix') : RWalk G.hD' RW :=
  scalarWalkRev G.hD' RW G.wideDom' j.1.1 j.1.2 j.2.1 j.2.2

/-- The cubes of a scalar walk: the cubes of the chain, with the radius `0`. -/
lemma mem_cubes_rev {S0 : SeqDom} {hM0 : 12 ≤ S0.L ^ S0.mM} {hR0 : 12 * S0.L ≤ S0.R}
    {ΩD : Set (Tor (ellT S0.L S0.mT))} {hD0 : GridDirichlet S0 hM0 hR0 ΩD} {RW : ℕ} (hw : SFBounds.WideDom S0 (S0.ef ⁻¹' ΩD))
    (q : Cube S0 hM0 hR0) (l : List (Cube S0 hM0 hR0)) (hq) (hc) (c : Cube S0 hM0 hR0 × ℕ) :
    c ∈ (scalarWalkRev hD0 RW hw q l hq hc).cubes ↔ c.2 = 0 ∧ c.1 ∈ q :: l := by
  show c ∈ ((q :: l).map fun c => (c, 0)).reverse ↔ _
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨c0, hc0, rfl⟩; exact ⟨rfl, hc0⟩
  · rintro ⟨h0, h1⟩; exact ⟨c.1, h1, by rw [← h0]⟩

/-- **The region of a scalar walk lies in a set iff the `□̃⁹` of its cubes do.** -/
lemma walkX_sub_iff {S0 : SeqDom} {hM0 : 12 ≤ S0.L ^ S0.mM} {hR0 : 12 * S0.L ≤ S0.R}
    {ΩD : Set (Tor (ellT S0.L S0.mT))} {hD0 : GridDirichlet S0 hM0 hR0 ΩD} {RW : ℕ} (hw : SFBounds.WideDom S0 (S0.ef ⁻¹' ΩD))
    (q : Cube S0 hM0 hR0) (l : List (Cube S0 hM0 hR0)) (hq) (hc) (Y : Set (Site (SequenceAverages.N0 S0))) :
    (scalarWalkRev hD0 RW hw q l hq hc).X ⊆ Y ↔ ∀ c ∈ q :: l, enl c 9 ⊆ Y := by
  unfold RWalk.X
  simp only [Set.iUnion₂_subset_iff]
  constructor
  · intro h c hcm
    exact h (c, 0) ((mem_cubes_rev hw q l hq hc _).2 ⟨rfl, hcm⟩)
  · intro h c hcm
    obtain ⟨h0, h1⟩ := (mem_cubes_rev hw q l hq hc _).1 hcm
    rw [h0]
    exact h c.1 h1

/-- The cubes of a scalar walk are in `𝒟`. -/
lemma inD_of_mem {S0 : SeqDom} {hM0 : 12 ≤ S0.L ^ S0.mM} {hR0 : 12 * S0.L ≤ S0.R}
    {ΩD : Set (Tor (ellT S0.L S0.mT))} {hD0 : GridDirichlet S0 hM0 hR0 ΩD} {RW : ℕ} (hw : SFBounds.WideDom S0 (S0.ef ⁻¹' ΩD))
    (q : Cube S0 hM0 hR0) (l : List (Cube S0 hM0 hR0)) (hq : (toDomainsDirichlet S0 hM0 hR0 hD0).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM0 hR0 hD0) (q :: l)) {c : Cube S0 hM0 hR0} (h : c ∈ q :: l) :
    (toDomainsDirichlet S0 hM0 hR0 hD0).InD c :=
  ((scalarWalkRev hD0 RW hw q l hq hc).mem (c, 0) ((mem_cubes_rev hw q l hq hc _).2 ⟨rfl, h⟩)).1

/-- **The forward map of the indices**, on the chains of good cubes. -/
def fwdI (j : G.Ix) (hj : ∀ c ∈ j.1.1 :: j.1.2, G.Good c) : G.Ix' :=
  ⟨(G.cm j.1.1, j.1.2.map G.cm), (G.cm_good (hj _ List.mem_cons_self)).1, by
    rw [show G.cm j.1.1 :: j.1.2.map G.cm = (j.1.1 :: j.1.2).map G.cm from rfl, List.isChain_map]
    exact j.2.2.imp_of_mem_imp fun a b ha hb h => (G.adj_cm_iff (hj a ha) (hj b hb)).2 h⟩

/-- **The backward map of the indices**, on the chains of good cubes. -/
def bwdI (j : G.Ix') (hj : ∀ c ∈ j.1.1 :: j.1.2, G.Good' c) : G.Ix :=
  ⟨(G.preC j.1.1, j.1.2.map G.preC), (G.preC_spec (hj _ List.mem_cons_self)).2.1, by
    rw [show G.preC j.1.1 :: j.1.2.map G.preC = (j.1.1 :: j.1.2).map G.preC from rfl, List.isChain_map]
    refine j.2.2.imp_of_mem_imp fun a b ha hb h => ?_
    have ha' := G.preC_spec (hj a ha)
    have hb' := G.preC_spec (hj b hb)
    rw [← G.adj_cm_iff ha'.2 hb'.2, ha'.1, hb'.1]
    exact h⟩

end WGrid

namespace WGrid

variable (G : WGrid)

lemma goods {RW : ℕ} (ι : {ι : G.Ix // (G.ω RW ι).X ⊆ G.X}) : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.Good c :=
  fun c hc => ⟨inD_of_mem (RW := RW) G.wideDom _ _ ι.1.2.1 ι.1.2.2 hc,
    (walkX_sub_iff G.wideDom _ _ ι.1.2.1 ι.1.2.2 G.X).1 ι.2 c hc⟩

lemma goods' {RW : ℕ} (ι : {ι : G.Ix' // (G.ω' RW ι).X ⊆ G.τ.map '' G.X}) :
    ∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.Good' c :=
  fun c hc => ⟨inD_of_mem (RW := RW) G.wideDom' _ _ ι.1.2.1 ι.1.2.2 hc,
    (walkX_sub_iff G.wideDom' _ _ ι.1.2.1 ι.1.2.2 _).1 ι.2 c hc⟩

/-- **The bijection of the indices whose walks lie in the regions.** -/
def eIx (RW : ℕ) : {ι : G.Ix // (G.ω RW ι).X ⊆ G.X} ≃ {ι' : G.Ix' // (G.ω' RW ι').X ⊆ G.τ.map '' G.X} where
  toFun ι := ⟨G.fwdI ι.1 (G.goods ι), by
    refine (walkX_sub_iff (RW := RW) G.wideDom' _ _ (G.fwdI ι.1 (G.goods ι)).2.1 (G.fwdI ι.1 (G.goods ι)).2.2 _).2 ?_
    intro c' hc'
    have hc'' : c' ∈ (ι.1.1.1 :: ι.1.1.2).map G.cm := hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc''
    exact (G.cm_good (G.goods ι c hc)).2⟩
  invFun ι' := ⟨G.bwdI ι'.1 (G.goods' ι'), by
    refine (walkX_sub_iff (RW := RW) G.wideDom _ _ (G.bwdI ι'.1 (G.goods' ι')).2.1 (G.bwdI ι'.1 (G.goods' ι')).2.2 _).2 ?_
    intro c hc
    have hc'' : c ∈ (ι'.1.1.1 :: ι'.1.1.2).map G.preC := hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc''
    exact (G.preC_spec (G.goods' ι' c' hc')).2.2⟩
  left_inv ι := by
    apply Subtype.ext; apply Subtype.ext
    show (G.preC (G.cm ι.1.1.1), (ι.1.1.2.map G.cm).map G.preC) = ι.1.1
    refine Prod.ext (G.preC_cm (G.goods ι _ List.mem_cons_self)) ?_
    show (ι.1.1.2.map G.cm).map G.preC = ι.1.1.2
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ι.1.1.2]
    exact List.map_congr_left fun c hc => G.preC_cm (G.goods ι c (List.mem_cons_of_mem _ hc))
  right_inv ι' := by
    apply Subtype.ext; apply Subtype.ext
    show (G.cm (G.preC ι'.1.1.1), (ι'.1.1.2.map G.preC).map G.cm) = ι'.1.1
    refine Prod.ext (G.preC_spec (G.goods' ι' _ List.mem_cons_self)).1 ?_
    show (ι'.1.1.2.map G.preC).map G.cm = ι'.1.1.2
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ι'.1.1.2]
    exact List.map_congr_left fun c hc => (G.preC_spec (G.goods' ι' c (List.mem_cons_of_mem _ hc))).1

end WGrid

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- **`eq:walk-locality` for the family `fac·G'^T_ω𝒟'`** (`family_sup_T`): the transport on `X` carries the term of a
reversed scalar walk whose region lies in `X` to the term of the image walk, at quadruples related by `τ` on the
region; the difference `𝒟'` in the direction `μ` goes to that in the direction `σ(μ)`; the index bijection is `eIx`. -/
theorem famTransport_supT {N : ℕ} [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) (𝒟' : Option (Bool × Fin 4)) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T 𝒟' •
        (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U j.1.1 j.1.2 * diffSel Φ.U 𝒟')))
      (G.ω' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T' (permSel G.τ.σ 𝒟') •
        (scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ.U j.1.1 j.1.2 * diffSel Φ.U (permSel G.τ.σ 𝒟')))) := by
  refine ⟨G.eIx RW, fun ι => ⟨?_, fun Φ Φ' _ hEq f => ?_⟩⟩
  · -- the image walk
    show ((G.cm ι.1.1.1 :: ι.1.1.2.map G.cm).map fun c => (c, 0)).reverse =
      (((ι.1.1.1 :: ι.1.1.2).map fun c => (c, 0)).reverse).map fun c => (G.cm c.1, c.2)
    simp only [List.map_reverse, List.map_map, List.map_cons, Function.comp_def]
  · -- the terms
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    have hN3 : 3 ≤ SequenceAverages.N0 G.T := by
      have := G.hsm40
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
      omega
    have hN3' : 3 ≤ SequenceAverages.N0 G.T' := by
      have := G.hsm40'
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC')
      omega
    have hgood := G.goods ι
    -- the region of the walk and the configurations on it
    have hωX : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, enl c 9 ⊆ (G.ω RW ι.1).X :=
      (walkX_sub_iff G.wideDom _ _ ι.1.2.1 ι.1.2.2 _).1 subset_rfl
    have hU : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, ∀ z ∈ enl c 9, ∀ μ, z + CoreLean.unit _ μ ∈ enl c 9 →
        Φ'.U (G.τ.σ μ) (G.τ.map z) = Φ.U μ z := fun c hc z hz μ hzμ => by
      have hz1 := hωX c hc hz
      have hz2 := hωX c hc hzμ
      have hzX := ι.2 hz1
      have hzX' := ι.2 hz2
      have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit hN3 hN3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    have hok : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.CubeOK Φ.U Φ'.U c := fun c hc =>
      G.cubeOK_of_region Φ.U Φ'.U c (hgood c hc).1 (hgood c hc).2 (hU c hc)
        (hEq.2.imp id fun hg z hz => hg z (hωX c hc hz))
    show (supFac G.T' (permSel G.τ.σ 𝒟') • (scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ'.U (G.cm ι.1.1.1)
        (ι.1.1.2.map G.cm) * diffSel Φ'.U (permSel G.τ.σ 𝒟'))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X ((supFac G.T 𝒟' • (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U ι.1.1.1
        ι.1.1.2 * diffSel Φ.U 𝒟')) f)
    exact G.supT_term Φ.U Φ'.U 𝒟' ι.1.1.1 ι.1.1.2 hok f

end WGrid

end GridMaps
end CoreLean
