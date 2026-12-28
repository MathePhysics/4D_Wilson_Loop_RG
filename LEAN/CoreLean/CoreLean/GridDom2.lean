module

public import CoreLean.GridDom1

@[expose] public section

/-! # Admissibility is carried by a grid map

A grid map gives correspondences of the cubes `□̃^a` with `(τ□)̃^a` in both directions: `τ` itself, from `□̃^a` into
`(τ□)̃^a` (`corrPull`), and its inverse on `(τ□)̃^a` (`corrPush`), whose unit steps are carried because
`τ(z) = τ(x) + e_μ` forces `z = x + e_μ` (`GridMap.pre_add_unit`). The quadruples related by the transport on a set
`Y ⊂ X` agree there with the pull-backs (`eqOn_comap_push`, `eqOn_comap_pull`), and the cubes of `𝒟'` whose `□̃^a`
lie in `τ(Y)` are the images of the cubes of `𝒟` whose `□̃^a` lie in `Y` (`pre_cube_r`). So a quadruple on `Y` is
admissible for a family of local domains if and only if its transport is admissible for the corresponding family
(`admissible_push`, `admissible_pull`): the proof of `lem:walk-locality`, "A pair on the bonds of `X(ω)` is admissible
if and only if its restrictions to the cubes `□̃^{r+9} ⊂ X(ω)` lie in the local domains; by the first step these cubes
correspond under `τ`, and so admissibility is carried".
* `GridMap.pre_add_unit`, `WGrid.corrPull`, `WGrid.corrPush`, `WGrid.eqOn_comap_push`, `WGrid.eqOn_comap_pull`,
  `WGrid.pre_cube_r`, `WGrid.admissible_push`, `WGrid.admissible_pull`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N : ℕ}

/-- **A unit step in the image comes from a unit step**: `τ(z) = τ(x) + e_{σ(μ)}` with `x, z ∈ X` forces `z = x + e_μ`, both
tori of side at least `3`. -/
theorem GridMap.pre_add_unit {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    (hN : 3 ≤ SequenceAverages.N0 S) (hN' : 3 ≤ SequenceAverages.N0 S') {x z : Site (SequenceAverages.N0 S)}
    (hx : x ∈ X) (hz : z ∈ X) (μ : Fin 4) (h : τ.map z = τ.map x + CoreLean.unit _ (τ.σ μ)) :
    z = x + CoreLean.unit _ μ := by
  have hu : ∀ {m : ℕ}, 3 ≤ m → ∀ κ ν : Fin 4,
      ((CoreLean.unit m κ ν : ZMod m)).valMinAbs = if ν = κ then 1 else 0 := by
    intro m hm κ ν
    have : NeZero m := ⟨by omega⟩
    by_cases hνμ : ν = κ
    · subst hνμ
      simp only [CoreLean.unit, Pi.single_eq_same, ite_true]
      have : ((1 : ℤ) : ZMod m).valMinAbs = 1 := Blocks.valMinAbs_intCast (by omega) (by omega)
      simpa using this
    · simp only [CoreLean.unit, Pi.single_eq_of_ne hνμ, hνμ, ite_false, ZMod.valMinAbs_zero]
  funext ν
  have hd := τ.valMinAbs_sub hz hx ν
  rw [h, Pi.add_apply, add_sub_cancel_left, hu hN'] at hd
  simp only [EmbeddingLike.apply_eq_iff_eq] at hd
  have e : z ν - x ν = CoreLean.unit _ μ ν := by
    rw [← ZMod.coe_valMinAbs (z ν - x ν), ← hd, ← hu hN μ ν, ZMod.coe_valMinAbs]
  rw [Pi.add_apply, ← e]
  ring

namespace WGrid

variable (G : WGrid)

/-- A cube of `𝒟` with `□̃^a ⊂ X`, `a ≥ 9`, `InD`, is good. -/
lemma good_of {q : Cube G.T G.hM G.hR} (hq : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) {a : ℕ} (ha : 9 ≤ a)
    (hX : enl q a ⊆ G.X) : G.Good q :=
  ⟨hq, (enl_mono q ha).trans hX⟩

/-- **The grid map as a correspondence** of `□̃^a ⊂ X` with `(τ□)̃^a`, for a good cube. -/
def corrPull {q : Cube G.T G.hM G.hR} (hq : G.Good q) {a : ℕ} (hX : enl q a ⊆ G.X) :
    SiteCorr (S := G.T') (S' := G.T) (enl (G.cm q) a) (enl q a) where
  σ := G.τ.σ
  ψ := G.τ.map
  maps := fun x hx => by
    have hlev := G.good_level hq
    exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) (hq.2 (refSite_mem_enl q 9)) (hq.2 (ciSite_mem_enl q 9)) a
      (hX hx)).1 hx
  unit_step := fun μ x hx hxe => G.τ.map_add_unit G.N3 G.N3' μ (hX hx) (hX hxe)
  vma := fun x x' hx hx' μ => G.τ.valMinAbs_sub (hX hx') (hX hx) μ

open Classical in
/-- The inverse of the grid map on `(τ□)̃^a`. -/
def preMap (q : Cube G.T G.hM G.hR) (a : ℕ) (y : Site (SequenceAverages.N0 G.T')) : Site (SequenceAverages.N0 G.T) :=
  if h : ∃ x ∈ enl q a, G.τ.map x = y then h.choose else 0

lemma preMap_spec {q : Cube G.T G.hM G.hR} {a : ℕ} {y : Site (SequenceAverages.N0 G.T')}
    (h : ∃ x ∈ enl q a, G.τ.map x = y) : G.preMap q a y ∈ enl q a ∧ G.τ.map (G.preMap q a y) = y := by
  unfold preMap
  rw [dite_cond_eq_true (eq_true h)]
  exact h.choose_spec

/-- Every point of `(τ□)̃^a` is an image of a point of `□̃^a ⊂ X`. -/
lemma pre_exists {q : Cube G.T G.hM G.hR} (hq : G.Good q) {a : ℕ} (hX : enl q a ⊆ G.X)
    (hsm : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) {y : Site (SequenceAverages.N0 G.T')}
    (hy : y ∈ enl (G.cm q) a) : ∃ x ∈ enl q a, G.τ.map x = y := by
  have hlev := G.good_level hq
  refine G.τ.enl_image' G.hk G.hL rfl q (by omega) a hX ?_ hy
  show 2 * (a + 1) * G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ _
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right G.S.Lpos (by omega))) hsm

/-- **The inverse of the grid map as a correspondence** of `(τ□)̃^a` with `□̃^a ⊂ X`, for a good cube. -/
def corrPush {q : Cube G.T G.hM G.hR} (hq : G.Good q) {a : ℕ} (hX : enl q a ⊆ G.X)
    (hsm : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) :
    SiteCorr (S := G.T) (S' := G.T') (enl q a) (enl (G.cm q) a) where
  σ := G.τ.σ.symm
  ψ := G.preMap q a
  maps := fun y hy => (G.preMap_spec (G.pre_exists hq hX hsm hy)).1
  unit_step := fun μ y hy hye => by
    obtain ⟨h1, h2⟩ := G.preMap_spec (G.pre_exists hq hX hsm hy)
    obtain ⟨h3, h4⟩ := G.preMap_spec (G.pre_exists hq hX hsm hye)
    obtain ⟨κ, rfl⟩ := G.τ.σ.surjective μ
    rw [Equiv.symm_apply_apply]
    exact G.τ.pre_add_unit G.N3 G.N3' (hX h1) (hX h3) κ (by rw [h4, h2])
  vma := fun y y' hy hy' μ => by
    obtain ⟨h1, h2⟩ := G.preMap_spec (G.pre_exists hq hX hsm hy)
    obtain ⟨h3, h4⟩ := G.preMap_spec (G.pre_exists hq hX hsm hy')
    obtain ⟨κ, rfl⟩ := G.τ.σ.surjective μ
    rw [Equiv.symm_apply_apply, ← G.τ.valMinAbs_sub (hX h3) (hX h1) κ, h2, h4]

lemma corrPush_map {q : Cube G.T G.hM G.hR} (hq : G.Good q) {a : ℕ} (hX : enl q a ⊆ G.X)
    (hsm : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) {y : Site (SequenceAverages.N0 G.T')}
    (hy : y ∈ enl (G.cm q) a) : G.τ.map ((G.corrPush hq hX hsm).ψ y) = y :=
  (G.preMap_spec (G.pre_exists hq hX hsm hy)).2

/-- **The transport agrees with the pull-back along the inverse** on `(τ□)̃^a`, for `□̃^a ⊂ Y ⊂ X`. -/
theorem eqOn_comap_push {q : Cube G.T G.hM G.hR} (hq : G.Good q) {a : ℕ} {Y : Set (Site (SequenceAverages.N0 G.T))}
    (hY : Y ⊆ G.X) (haY : enl q a ⊆ Y) (hsm : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hE : G.τ.QuadCorr Y Φ Φ') :
    Φ'.EqOn (Φ.comap (G.corrPush hq (haY.trans hY) hsm).σ (G.corrPush hq (haY.trans hY) hsm).ψ) (enl (G.cm q) a) := by
  set C := G.corrPush hq (haY.trans hY) hsm
  have hmem : ∀ y ∈ enl (G.cm q) a, y ∈ G.τ.map '' Y := fun y hy =>
    ⟨C.ψ y, haY (C.maps y hy), G.corrPush_map hq (haY.trans hY) hsm hy⟩
  have hval : ∀ y ∈ enl (G.cm q) a, _ := fun y hy =>
    G.τ.transportQuad_map (Y := Y) Φ (haY (C.maps y hy)) (hY (haY (C.maps y hy)))
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hE
  refine ⟨fun y hy => ?_, fun μ y hy hye => ?_, fun μ ν y hy h1' h2' h3' => ?_⟩
  · rw [h1 y (hmem y hy)]
    have := (hval y hy).2.2.1
    rw [G.corrPush_map hq (haY.trans hY) hsm hy] at this
    exact this
  · obtain ⟨κ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨e1, e2⟩ := h2 (G.τ.σ κ) y (hmem y hy) (hmem _ hye)
    have hs : C.σ (G.τ.σ κ) = κ := G.τ.σ.symm_apply_apply κ
    have hv := hval y hy
    rw [G.corrPush_map hq (haY.trans hY) hsm hy] at hv
    exact ⟨(e1.trans (hv.1 κ)).trans (congrArg (fun i => Φ.U i (C.ψ y)) hs.symm),
      (e2.trans (hv.2.2.2 κ)).trans (congrArg (fun i => Φ.p i (C.ψ y)) hs.symm)⟩
  · obtain ⟨κ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨ι, rfl⟩ := G.τ.σ.surjective ν
    have hs : C.σ (G.τ.σ κ) = κ := G.τ.σ.symm_apply_apply κ
    have hs' : C.σ (G.τ.σ ι) = ι := G.τ.σ.symm_apply_apply ι
    have hv := hval y hy
    rw [G.corrPush_map hq (haY.trans hY) hsm hy] at hv
    exact ((h3 _ _ y (hmem y hy) (hmem _ h1') (hmem _ h2') (hmem _ h3')).trans (hv.2.1 κ ι)).trans
      (congrArg₂ (fun i j => Φ.K i j (C.ψ y)) hs.symm hs'.symm)

/-- **The quadruple agrees with the pull-back of the transport along the grid map** on `□̃^a ⊂ Y ⊂ X`. -/
theorem eqOn_comap_pull {q : Cube G.T G.hM G.hR} (hq : G.Good q) {a : ℕ} {Y : Set (Site (SequenceAverages.N0 G.T))}
    (hY : Y ⊆ G.X) (haY : enl q a ⊆ Y) {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    (hE : G.τ.QuadCorr Y Φ Φ') :
    Φ.EqOn (Φ'.comap (G.corrPull hq (haY.trans hY)).σ (G.corrPull hq (haY.trans hY)).ψ) (enl q a) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hE
  have hm : ∀ x ∈ enl q a, G.τ.map x ∈ G.τ.map '' Y := fun x hx => ⟨x, haY hx, rfl⟩
  have hstep : ∀ μ x, x ∈ enl q a → x + CoreLean.unit _ μ ∈ enl q a →
      G.τ.map (x + CoreLean.unit _ μ) = G.τ.map x + CoreLean.unit _ (G.τ.σ μ) :=
    fun μ x hx hxe => G.τ.map_add_unit G.N3 G.N3' μ (hY (haY hx)) (hY (haY hxe))
  refine ⟨fun x hx => ?_, fun μ x hx hxe => ?_, fun μ ν x hx h1' h2' h3' => ?_⟩
  · exact ((G.τ.transportQuad_map Φ (haY hx) (hY (haY hx))).2.2.1.symm.trans (h1 _ (hm x hx)).symm)
  · have e := h2 (G.τ.σ μ) (G.τ.map x) (hm x hx) (by rw [← hstep μ x hx hxe]; exact hm _ hxe)
    have hv := G.τ.transportQuad_map Φ (haY hx) (hY (haY hx))
    exact ⟨(hv.1 μ).symm.trans e.1.symm, (hv.2.2.2 μ).symm.trans e.2.symm⟩
  · have e2 : G.τ.map (x + CoreLean.unit _ μ + CoreLean.unit _ ν) =
        G.τ.map x + CoreLean.unit _ (G.τ.σ μ) + CoreLean.unit _ (G.τ.σ ν) := by
      rw [hstep ν _ h1' h3', hstep μ x hx h1']
    have e := h3 (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) (hm x hx) (by rw [← hstep μ x hx h1']; exact hm _ h1')
      (by rw [← hstep ν x hx h2']; exact hm _ h2') (by rw [← e2]; exact hm _ h3')
    have hv := G.τ.transportQuad_map Φ (haY hx) (hY (haY hx))
    exact (hv.2.1 μ ν).symm.trans e.symm

/-- **The cubes of `𝒟'` whose `□̃^a` lie in `τ(Y)` are images** of cubes of `𝒟` whose `□̃^a` lie in `Y`, `Y ⊂ X`,
`a ≥ 9`, the cube `□̃^{a}` less than half of both periods. -/
theorem pre_cube_r (c' : Cube G.T' G.hM' G.hR') (hc' : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD c')
    {Y : Set (Site (SequenceAverages.N0 G.T))} (hY : Y ⊆ G.X) {a : ℕ} (ha : 9 ≤ a) (hsub' : enl c' a ⊆ G.τ.map '' Y)
    (hsm' : 2 * (a + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T') :
    ∃ c : Cube G.T G.hM G.hR, G.cm c = c' ∧ (toDomainsDirichlet _ G.hM G.hR G.hD).InD c ∧ enl c a ⊆ Y := by
  obtain ⟨c, hcc, hInD, h9⟩ := G.pre_cube c' hc' ((enl_mono c' ha).trans (hsub'.trans (Set.image_mono hY)))
  have hg : G.Good c := ⟨hInD, h9⟩
  have hlev := G.good_level hg
  have href := h9 (refSite_mem_enl c 9)
  have hy := h9 (ciSite_mem_enl c 9)
  have hτy : G.τ.map (ciSite c) = ciSite c' := by
    rw [← hcc]; exact (G.τ.ciSite_cubeMap G.hk G.hL rfl c (by omega) href hy).symm
  set P : ℤ := ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) with hP
  have hPc : ((G.T.L ^ (G.T.mM + (c.1 : ℕ)) : ℕ) : ℤ) = P := rfl
  have hlev' : (c'.1 : ℕ) = (c.1 : ℕ) := by rw [← hcc]; rfl
  have hPc' : ((G.T'.L ^ (G.T'.mM + (c'.1 : ℕ)) : ℕ) : ℤ) = P := by
    simp only [hP]
    show ((G.S'.L ^ (G.mw + (c'.1 : ℕ)) : ℕ) : ℤ) = _
    rw [hlev', G.hL]
  have hP1 : (1 : ℤ) ≤ P := by simp only [hP]; exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hN' : 2 * (((a + 1 : ℕ) : ℤ) * P) < (SequenceAverages.N0 G.T' : ℤ) := by
    simp only [hP]
    have hPn : G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    exact_mod_cast (show 2 * ((a + 1) * G.S.L ^ (G.mw + (c.1 : ℕ))) < SequenceAverages.N0 G.T' by
      rw [← mul_assoc]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hPn) hsm')
  have hNw' : 2 * (((a + 1 : ℕ) : ℤ) * P) < (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := hN'
  -- the box of the radius `(a + 1)P` around the corner site lies in `X`
  have hbox : ∀ w : Fin 4 → ℤ, (∀ i, -(((a + 1 : ℕ) : ℤ) * P) + 1 ≤ w i ∧ w i ≤ ((a + 1 : ℕ) : ℤ) * P) →
      LatticePaths.ofs (ciSite c) w ∈ G.X := by
    refine G.τ.box_pre hy (-(((a + 1 : ℕ) : ℤ) * P) + 1) (((a + 1 : ℕ) : ℤ) * P) (by omega) (by omega) fun w hw => ?_
    have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      obtain ⟨h1, h2⟩ := hw i
      rcases abs_cases (w i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    refine Set.image_mono hY (hsub' ?_)
    rw [mem_enl_iff_vma]
    intro ν
    rw [hτy, vma_ofs_sub _ w hs ν, hPc']
    obtain ⟨h1, h2⟩ := hw ν
    constructor <;> omega
  refine ⟨c, hcc, hInD, fun x hx => ?_⟩
  have hxX : x ∈ G.X := by
    rw [ofs_vma (ciSite c) x]
    refine hbox _ fun ν => ?_
    rw [mem_enl_iff_vma (hM := G.hM) (hR := G.hR)] at hx
    obtain ⟨h1, h2⟩ := hx ν
    rw [hPc] at h1 h2
    constructor <;> omega
  have himg : G.τ.map x ∈ enl c' a := by
    rw [← hcc]; exact (G.τ.mem_enl_map G.hk G.hL rfl c (by omega) href hy a hxX).1 hx
  obtain ⟨z, hz, hzx⟩ := hsub' himg
  rw [← G.τ.injOn (hY hz) hxX hzx]
  exact hz

/-- **Admissibility is carried to the transport** (`lem:walk-locality`, the admissibility of `τ_*q`), for corresponding
families of local domains, on a set `Y ⊂ X`, the cubes `□̃^{R_W+9}` less than half of both periods. -/
theorem admissible_push {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : DomCorr 𝔔 𝔔') {RW : ℕ}
    {Y : Set (Site (SequenceAverages.N0 G.T))} (hY : Y ⊆ G.X)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T') {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 Y Φ) (hE : G.τ.QuadCorr Y Φ Φ') :
    WalkFamilies.Admissible G.hD' RW 𝔔' (G.τ.map '' Y) Φ' := by
  intro q' r hq' hr hsub'
  have hP := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
  have hsa : 2 * (r + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hsm
  have hsa' : 2 * (r + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hsm'
  obtain ⟨q, rfl, hInD, hqY⟩ := G.pre_cube_r q' hq' hY (a := r + 9) (by omega) hsub' hsa'
  have hg := G.good_of hInD (a := r + 9) (by omega) (hqY.trans hY)
  exact h𝔔 q (G.cm q) r rfl (G.corrPush hg (hqY.trans hY) hsa) Φ Φ' (G.eqOn_comap_push hg hY hqY hsa hE)
    (hΦ q r hInD hr hqY)

/-- **Admissibility of the transport gives admissibility** (`lem:walk-locality`, the converse), for corresponding
families of local domains, on a set `Y ⊂ X`. -/
theorem admissible_pull {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : DomCorr 𝔔' 𝔔) {RW : ℕ}
    {Y : Set (Site (SequenceAverages.N0 G.T))} (hY : Y ⊆ G.X)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' (G.τ.map '' Y) Φ')
    (hE : G.τ.QuadCorr Y Φ Φ') : WalkFamilies.Admissible G.hD RW 𝔔 Y Φ := by
  intro q r hq hr hsub
  have hsa : 2 * (r + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hsm
  have hg := G.good_of hq (a := r + 9) (by omega) (hsub.trans hY)
  have h0 : enl q 0 ⊆ G.X := (enl_mono q (by omega)).trans (hsub.trans hY)
  have hlev : (q.1 : ℕ) ≤ G.n := index_le_of_InD G.S G.mw G.hmw G.hC G.hD q hq
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hsm0 := G.hsm
  have hsm0' := G.hsm'
  have hq' := (G.τ.inD_cubeMap_iff G.hk G.hL rfl G.hD G.hD' G.hcorr G.hDcorr q (by omega) h0
    (by show 2 * G.S.L ^ (G.mw + (q.1 : ℕ)) < _; omega) (by show 2 * G.S.L ^ (G.mw + (q.1 : ℕ)) < _; omega)).2 hq
  have hsub' : enl (G.cm q) (r + 9) ⊆ G.τ.map '' Y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := G.pre_exists hg (hsub.trans hY) hsa hy
    exact ⟨x, hsub hx, rfl⟩
  exact h𝔔 (G.cm q) q r rfl (G.corrPull hg (hsub.trans hY)) Φ' Φ (G.eqOn_comap_pull hg hY hsub hE)
    (hΦ' (G.cm q) r hq' hr hsub')

end WGrid

end GridMaps
end CoreLean
