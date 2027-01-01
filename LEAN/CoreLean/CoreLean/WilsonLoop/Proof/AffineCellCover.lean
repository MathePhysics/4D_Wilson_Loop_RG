module

public import CoreLean.WilsonLoop.Core.ClassAgreement
public import CoreLean.WilsonLoop.Core.CoverGridMap
public import CoreLean.WilsonLoop.Core.NearPairDerived
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.WilsonLoop.Core.TorusFamilyRegular
public import CoreLean.WilsonLoop.Proof.AffineCellTerm
public import CoreLean.WilsonLoop.Proof.DomainSeqCover
public import CoreLean.WilsonLoop.Proof.TorusLift
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompRightInverse

/-!
# The affine Hessian on successive covering tori

Supplement `lem:cell-identity`, first paragraph. The contribution of a finite set of
cube indices stabilises as soon as the box about the cell fits inside half a period.
We assume that the families on consecutive covers agree on small domains (Core
`eq:small-domain-agreement`, expected from [WL] `lem:infinite-volume`(ii)). In the chart with
independent second entry, the second derivatives at the trivial pair depend only on values
near it. Thus agreement on any classes containing the pairs of a neighbourhood suffices
(`Cover.AgreeOnClasses`).

For the spaces `𝔘^c_j(X; α₀, α₁)`, `Cover.agreeOnClasses_pairSpace_iff` identifies this agreement
with `Cover.AgreeOnSmallDomains`, and `StepFrame.eventually_nearChart_mem` gives the neighbourhood
by Core `prop:space-stability`(ii).
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField RetainedVariational Cover CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem}

/-- The chart about the trivial pair takes values in the space on the frame's
reference sequence (Core `prop:space-stability`(ii), Supplement `lem:cell-identity`).

The near pairs of a uniform size are representatives over the gauge field `1`
(`exists_pairSpaceRep_nearPair`). With the condition `PairGridGood` on the numbers the statement
would also follow from `exists_mem_pairSpace_of_isFieldOfSize` through
`exists_pairOnEquiv_mem_pairSpace`; `cellIdentity_infiniteVolume` does not assume this condition. -/
theorem StepFrame.eventually_nearChart_mem (Φ : StepFrame C G) (hL : 28 ≤ C.L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} (hP₀ : P₀.Good)
    (hP : Φ.Pd.setting.consts.SameNumbers P₀) {α₀ α₁ : ℝ} (ha : 0 < α₀) (ha' : 0 < α₁)
    {j : ℕ} (hj : j ≤ C.k) (X : Finset (Site C.size)) :
    ∀ᶠ v in 𝓝 (0 : NearForms C.size Φ.c.hG),
      pairOnEquiv (Φ.D₀.ef_preimage_toTorus X) (nearChart Φ.c.hG (C.spacing 0) X v) ∈
        pairSpace₂ Φ.Q₀ j (C.toTorus X) α₀ α₁ := by
  obtain ⟨ρ, hρ, H⟩ := exists_pairSpaceRep_nearPair hL hP₀ ha ha'
  obtain ⟨K, _, hK⟩ := exists_isNearSize_norm Φ.c.hG C.toScales X j Φ.Pd.βd
  have ht : Tendsto (fun v : NearForms C.size Φ.c.hG ↦ K * ‖v‖) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
  filter_upwards [ht.eventually (Iio_mem_nhds hρ)] with v hv
  obtain ⟨-, A', hr⟩ := H Φ.Pd rfl hP Φ.D₀ hj ((hK v).mono (le_of_lt hv))
  exact ⟨_, A', hr⟩

open Blocks
local notation "red" => criticalRegularPeriodReduction
local notation "idx" n:arg x:arg => (fun μ ↦ ((x μ : ℤ) : ZMod n))
local notation "box" b:arg r:arg =>
  Fintype.piFinset (fun μ ↦ Finset.Icc (b μ - (r : ℕ)) (b μ + (r : ℕ)))

section Geometry
variable {n n' R : ℕ} [NeZero n] [NeZero n'] {b : Fin 4 → ℤ}
  {X : Finset (Fin 4 → ℤ)}

omit [NeZero n] [NeZero n'] in
private theorem red_idx (hd : n ∣ n') (x : Fin 4 → ℤ) :
    red hd (idx n' x) = idx n x := by
  funext μ
  exact map_intCast (ZMod.castHom hd (ZMod n)) _

omit [NeZero n] [NeZero n'] in
private theorem image_red (hd : n ∣ n') (X : Finset (Fin 4 → ℤ)) :
    (X.image fun x ↦ idx n' x).image (red hd) = X.image fun x ↦ idx n x := by
  rw [image_image]
  exact image_congr fun x _ ↦ red_idx hd x

omit [NeZero n] in
private theorem dist_idx (hX : X ⊆ box b R) {x : Site n'}
    (hx : x ∈ X.image fun y ↦ idx n' y) : dinf x (idx n' b) ≤ R := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  refine dinf_le_iff.2 fun μ ↦ ?_
  rw [← Int.cast_sub]
  have := mem_Icc.1 (Fintype.mem_piFinset.1 (hX hy) μ)
  exact (cd_intCast_le _).trans (by omega)

omit [NeZero n] in
/-- On a box narrower than the period, reduction modulo the smaller period is injective, and
preserves and reflects wall adjacency (Supplement `lem:cell-identity`). -/
theorem cubeMap_criticalRegularPeriodReduction_of_subset (hd : n ∣ n') (hX : X ⊆ box b R)
    (hR : 2 * R + 1 < n) : CubeMap (red hd) (X.image fun x ↦ idx n' x) := by
  have close {x y : Site n'} (hx : x ∈ X.image fun z ↦ idx n' z)
      (hy : y ∈ X.image fun z ↦ idx n' z) : dinf x y ≤ 2 * R := by
    have h := dinf_triangle x (idx n' b) y
    rw [dinf_comm (idx n' b) y] at h
    exact h.trans (by rw [two_mul]; exact Nat.add_le_add (dist_idx hX hx) (dist_idx hX hy))
  have hi : Set.InjOn (red hd) (X.image fun x ↦ idx n' x) :=
    fun _ hx _ hy he ↦ eq_of_criticalRegularPeriodReduction_eq hd he
      ((close hx hy).trans_lt (by omega))
  have hw (x : Site n') (p) : red hd (wallNbr _ x p) = wallNbr _ (red hd x) p := by
    rcases p with ⟨μ, s⟩
    cases s
    · exact (red_sub hd x (unit n' μ)).trans (by rw [red_unit]; rfl)
    · exact (red_add hd x (unit n' μ)).trans (by rw [red_unit]; rfl)
  refine ⟨hi, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hne, p, he⟩
    have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
    refine ⟨hxy, p, eq_of_criticalRegularPeriodReduction_eq hd (he.trans (hw x p).symm) ?_⟩
    have hn : (wallGraph (ZMod n')).Adj x (wallNbr _ x p) :=
      ⟨fun h ↦ hne ((congrArg (red hd) h).trans ((hw x p).trans he.symm)), p, rfl⟩
    have hd₁ := dinf_le_iff.2 (Cubes.near_iff.1 (Cubes.touch_of_adj hn))
    exact (dinf_triangle y x _).trans_lt (by have := close hy hx; omega)
  · rintro ⟨hne, p, he⟩
    exact ⟨fun h ↦ hne (hi hx hy h), p, (congrArg _ he).trans (hw x p)⟩

/-- Reduction maps the base points of a cell one to one onto those of the reduced cell, if the
latter are not more. -/
private theorem bijOn_pointsIn_sites {g c : CubeGrid n} {g' c' : CubeGrid n'} (hd : n ∣ n')
    (hs : g'.side = g.side) (ht : c'.side = c.side) (x : g'.Idx)
    (hcard : #(c.pointsIn (g.sites (red (num_dvd_num hs hd) x))) ≤ #(c'.pointsIn (g'.sites x))) :
    Set.BijOn (red (num_dvd_num ht hd)) (c'.pointsIn (g'.sites x))
      (c.pointsIn (g.sites (red (num_dvd_num hs hd) x))) := by
  have hmap : Set.MapsTo (red (num_dvd_num ht hd)) (c'.pointsIn (g'.sites x))
      (c.pointsIn (g.sites (red (num_dvd_num hs hd) x))) := by
    intro z hz
    apply mem_pointsIn.2
    rw [← criticalRegularPeriodReduction_centre hd ht,
      ← image_sites_criticalRegularPeriodReduction hd hs]
    exact mem_image_of_mem _ (mem_pointsIn.1 hz)
  have hinj : Set.InjOn (red (num_dvd_num ht hd)) (c'.pointsIn (g'.sites x)) := by
    intro z hz w hw he
    have h := injOn_unionSites_criticalRegularPeriodReduction hd hs (Y := {x}) (by simp)
    rw [unionSites_singleton] at h
    apply centre_injective
    apply h (mem_pointsIn.1 hz) (mem_pointsIn.1 hw)
    rw [criticalRegularPeriodReduction_centre hd ht, criticalRegularPeriodReduction_centre hd ht]
    exact congrArg c.centre he
  exact ⟨hmap, hinj, surjOn_of_injOn_of_card_le _ hmap hinj hcard⟩

omit [NeZero n] in
private theorem short_of_mem {g : CubeGrid n'} (hX : X ⊆ box b R)
    (hR : 4 * (R + 1) * g.side < n) {o x : Site n'}
    (ho : o ∈ g.sites (idx g.num b)) (hx : x ∈ g.unionSites (X.image fun y ↦ idx g.num y)) :
    2 * dinf x o < n := by
  have hx' := dinf_centre_le (g := g)
    (dinf_le_iff.1 (dist_idx hX (mem_unionSites.1 hx)))
  have ht := dinf_triangle x (g.centre (idx g.num b)) o
  rw [dinf_comm (g.centre (idx g.num b)) o] at ht
  have := mem_siteBox.1 (g.sites_subset_siteBox _ ho)
  rw [mul_assoc, add_mul, one_mul, mul_comm R] at hR
  omega

-- Read a union of integer-indexed cubes as the projection of a single real set.
private theorem projected_cells {S : Scales} {e : ℕ} (he : e ≤ S.mT + S.k)
    (X : Finset (Fin 4 → ℤ)) :
    S.toTorus ((S.grid e he).unionSites (X.image fun x ↦ idx (S.grid e he).num x)) =
      projR (ellT S.L S.mT) '' {w | ∃ x ∈ X, ∀ μ,
        |w μ - x μ * sp S.L S.k e| ≤ sp S.L S.k e / 2} := by
  rw [Scales.toTorus_unionSites]
  have hc (x : Fin 4 → ℤ) : S.emb ((S.grid e he).centre (idx (S.grid e he).num x)) =
      projR (ellT S.L S.mT) (fun μ ↦ x μ * sp S.L S.k e) :=
    funext fun μ ↦ Scales.emb_grid_centre_apply he _ μ (t := x μ) rfl
  ext z
  simp only [Set.mem_iUnion, exists_prop, mem_image, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    rw [cell_eq_image_projR (Lattices.sp_pos S.L_pos e).le, hc] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    refine ⟨fun μ ↦ x μ * sp S.L S.k e + v μ, ⟨x, hx, fun μ ↦ ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]
      exact hv μ
    · exact funext fun μ ↦ AddCircle.coe_add _ _ _
  · rintro ⟨w, ⟨x, hx, hw⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [cell_eq_image_projR (Lattices.sp_pos S.L_pos e).le, hc]
    refine ⟨fun μ ↦ w μ - x μ * sp S.L S.k e, hw, ?_⟩
    funext μ
    simp only [Pi.add_apply, projR, AddCircle.coe_sub, add_sub_cancel]

-- Lift by the shortest displacement from the chosen origin on the small torus.
private def sectionAt (n' : ℕ) (o : Fin 4 → ℤ) (x : Site n) : Site n' :=
  fun μ ↦ o μ + ((x μ - o μ).valMinAbs : ℤ)

omit [NeZero n] [NeZero n'] in
private theorem red_sectionAt (hd : n ∣ n') (o : Fin 4 → ℤ) (x : Site n) :
    red hd (sectionAt n' o x) = x := by
  funext μ
  simp only [sectionAt, criticalRegularPeriodReduction, map_add, map_intCast,
    ZMod.coe_valMinAbs, add_sub_cancel]

omit [NeZero n'] in
private theorem sectionAt_red (hd : n ∣ n') (o : Fin 4 → ℤ) {x : Site n'}
    (hx : 2 * dinf x (idx n' o) < n) : sectionAt n' o (red hd x) = x := by
  funext μ
  have hb := dinf_le_iff.1 (le_refl (dinf x (idx n' o))) μ
  unfold cd at hb
  have he : (red hd x μ - o μ).valMinAbs = (x μ - o μ).valMinAbs := by
    apply (ZMod.valMinAbs_spec _ _).2
    refine ⟨?_, by rw [Set.mem_Ioc]; omega⟩
    rw [← map_intCast (ZMod.castHom hd (ZMod n)) (x μ - o μ).valMinAbs,
       ZMod.coe_valMinAbs, map_sub, map_intCast]
    rfl
  simp [sectionAt, he]

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
private def readForms (hG : G.LieInput) (p : Site n → Site n') :
    NearForms n' hG →L[ℂ] NearForms n hG :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj
    (Sum.map (Prod.map id p) (Prod.map id p) i)

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
private theorem readForms_const (hG : G.LieInput) (hn : n ≤ n') (o : Fin 4 → ℤ)
    (a : ℝ) (F : Fin 4 → Fin 4 → Mat) :
    readForms hG (sectionAt n' o) (toNearForms hG (constCurvatureForm a (idx n' o) F, 0)) =
      toNearForms hG (constCurvatureForm a (idx n o) F, 0) := by
  funext i
  rcases i with ⟨μ, x⟩ | ⟨μ, x⟩
  · have he (ν : Fin 4) :
        (sectionAt n' o x ν - (o ν : ZMod n')).valMinAbs = (x ν - (o ν : ZMod n)).valMinAbs := by
      apply (ZMod.valMinAbs_spec _ _).2
      have h := ZMod.valMinAbs_mem_Ioc (x ν - (o ν : ZMod n))
      rw [Set.mem_Ioc] at h
      exact ⟨by simp [sectionAt], by rw [Set.mem_Ioc]; omega⟩
    change lieCProj hG (constCurvatureForm a (idx n' o) F μ (sectionAt n' o x)) =
      lieCProj hG (constCurvatureForm a (idx n o) F μ x)
    simp only [constCurvatureForm, LinearMap.coe_mk, AddHom.coe_mk, he]
  · rfl

private theorem small_projected_cells {S : Scales} {e : ℕ} (he : e ≤ S.mT + S.k)
    (hX : X ⊆ box b R) {p : ℝ} (hR : 4 * (R + 1 : ℝ) * sp S.L S.k e < p) :
    SmallIn (ellT S.L S.mT) p
      (S.toTorus ((S.grid e he).unionSites (X.image fun x ↦ idx (S.grid e he).num x))) := by
  rw [projected_cells]
  let a := sp S.L S.k e
  have ha : 0 < a := Lattices.sp_pos S.L_pos e
  refine ⟨fun μ ↦ (b μ - (R + 1 : ℝ)) * a, 2 * (R + 1 : ℝ) * a,
    by change 4 * (R + 1 : ℝ) * a < p at hR; linarith, Set.image_mono ?_⟩
  rintro w ⟨x, hx, hw⟩ μ
  have ht : (b μ : ℝ) - R ≤ x μ ∧ (x μ : ℝ) ≤ b μ + (R : ℝ) := by
    exact_mod_cast mem_Icc.1 (Fintype.mem_piFinset.1 (hX hx) μ)
  obtain ⟨h₁, h₂⟩ := abs_le.1 (show |w μ - x μ * a| ≤ a / 2 from hw μ)
  constructor <;> linarith only [h₁, h₂, ha, mul_le_mul_of_nonneg_right ht.1 ha.le,
    mul_le_mul_of_nonneg_right ht.2 ha.le]

omit [NeZero n] [NeZero n'] in
private theorem red_cast {m m' : ℕ} (e : n = m) (e' : n' = m')
    (hd : n ∣ n') (hd' : m ∣ m') (x : Site n') :
    red hd' (x.cast e') = (red hd x).cast e := by
  subst m m'
  rfl

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
private theorem pull_nearChart {S S' : SeqDom} {d : ℕ} (hc : IsCover S S' d)
    (hd : n ∣ n') {e : n = SequenceAverages.N0 S} {e' : n' = SequenceAverages.N0 S'}
    {Y : Finset (Site n)} {Y' : Finset (Site n')}
    {Z : Set (Tor (ellT S.L S.mT))} {Z' : Set (Tor (ellT S'.L S'.mT))}
    (hy : fineSet S Z = Site.cast e '' (Y : Set _))
    (hy' : fineSet S' Z' = Site.cast e' '' (Y' : Set _))
    (hmap : Set.MapsTo (red hd) Y' Y) (o : Fin 4 → ℤ)
    (hshort : ∀ x ∈ Y', 2 * dinf x (idx n' o) < n)
    (hG : G.LieInput) (a : ℂ) (v : NearForms n' hG) :
    pullPair hc Z' (pairOnEquiv hy (nearChart hG a Y (readForms hG (sectionAt n' o) v))) =
      pairOnEquiv hy' (nearChart hG a Y' v) := by
  let q := pairOnEquiv hy (nearChart hG a Y (readForms hG (sectionAt n' o) v))
  have hb (μ : Fin 4) (x : Site n') (hx : (μ, x) ∈ bondsIn Y') :
      (μ, red hd x) ∈ bondsIn Y := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hx
    exact mem_bondsIn.2 ⟨hmap h₁, by rw [← red_unit hd, ← red_add]; exact hmap h₂⟩
  apply (pairOnEquiv hy').symm.injective
  rw [Equiv.symm_apply_apply]
  refine PairOn.ext (funext ?_) (funext ?_)
  · rintro ⟨⟨μ, x⟩, hx⟩
    change supportedConfigValue S (fineSet S Z) q.1 μ (red (coverDvd hc 0) (x.cast e')) =
      expU ((Complex.I * a) • (v (.inl (μ, x)) : Mat))
    rw [red_cast e e' hd, supportedConfigValue_apply_cast hy, dite_eq_left (hb μ x hx)]
    unfold q
    rw [pairOnEquiv_apply_fst hy, Equiv.symm_apply_apply]
    change expU ((Complex.I * a) • (v (.inl (μ, sectionAt n' o (red hd x))) : Mat)) = _
    rw [sectionAt_red hd o (hshort x (mem_bondsIn.1 hx).1)]
  · rintro ⟨⟨μ, x⟩, hx⟩
    change formValue S Z q.2 μ (red (coverDvd hc 0) (x.cast e')) = (v (.inr (μ, x)) : Mat)
    rw [red_cast e e' hd, formValue_apply_cast hy, dite_eq_left (hb μ x hx)]
    unfold q
    rw [pairOnEquiv_apply_snd hy, Equiv.symm_apply_apply]
    change (v (.inr (μ, sectionAt n' o (red hd x))) : Mat) = _
    rw [sectionAt_red hd o (hshort x (mem_bondsIn.1 hx).1)]

end Geometry

omit [ConnectedSpace G.carrier] in
/-- Comparison at one pair of corresponding points of small domains
(Supplement `lem:cell-identity`, Core `eq:small-domain-agreement`). -/
private theorem mixed_cover {C' : CubeSystem} {j d : ℕ} (hj : j + 1 ≤ C.k)
    (hj' : j + 1 ≤ C'.k) (Φ : StepFrame C G) (Φ' : StepFrame C' G)
    (hc : IsCover Φ.D₀.toSeqDom Φ'.D₀.toSeqDom d) (hd : C.size ∣ C'.size)
    (E : ∀ i, ∀ hi : i ≤ C.k, RegularFamily N (C.pi i hi) (C.cells i hi))
    (E' : ∀ i, ∀ hi : i ≤ C'.k, RegularFamily N (C'.pi i hi) (C'.cells i hi))
    {𝒮 : ∀ X, Set (RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom X)}
    {𝒮' : ∀ X, Set (RetainedSmallField.PairOn (N := N) Φ'.D₀.toSeqDom X)}
    (hag : AgreeOnClasses hc (j + 1) 𝒮 𝒮' (regularTermFamily Φ.D₀ E (j + 1))
      (regularTermFamily Φ'.D₀ E' (j + 1)))
    {Y : Finset (C.pi (j + 1) hj).Idx} {Y' : Finset (C'.pi (j + 1) hj').Idx}
    (hy : Cubes.IsConn Y) (hy' : Cubes.IsConn Y')
    {z : (C.cells (j + 1) hj).Idx} {z' : (C'.cells (j + 1) hj').Idx}
    (hz' : z' ∈ (C'.cells (j + 1) hj').pointsIn ((C'.pi (j + 1) hj').unionSites Y'))
    (hz : torCovT (coverMul hc) (C'.emb ((C'.cells (j + 1) hj').centre z')) =
      C.emb ((C.cells (j + 1) hj).centre z))
    (hsm : SmallIn (ellT C'.L C'.mT) (ellT C.L C.mT)
      (C'.toTorus ((C'.pi (j + 1) hj').unionSites Y')))
    (him : torCovT (coverMul hc) '' C'.toTorus ((C'.pi (j + 1) hj').unionSites Y') =
      C.toTorus ((C.pi (j + 1) hj).unionSites Y))
    (hmap : Set.MapsTo (red hd) ((C'.pi (j + 1) hj').unionSites Y')
      ((C.pi (j + 1) hj).unionSites Y))
    (o : Fin 4 → ℤ) (hshort : ∀ x ∈ (C'.pi (j + 1) hj').unionSites Y',
      2 * dinf x (idx C'.size o) < C.size)
    (a : ℝ) (F F' : Fin 4 → Fin 4 → Mat)
    (hmem : ∀ᶠ v in 𝓝 (0 : NearForms C.size Φ.c.hG),
      pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi (j + 1) hj).unionSites Y))
        (nearChart Φ.c.hG a _ v) ∈
          𝒮 (C.toTorus ((C.pi (j + 1) hj).unionSites Y)))
    (hmem' : ∀ᶠ v in 𝓝 (0 : NearForms C'.size Φ'.c.hG),
      pairOnEquiv (Φ'.D₀.ef_preimage_toTorus ((C'.pi (j + 1) hj').unionSites Y'))
        (nearChart Φ'.c.hG a _ v) ∈
          𝒮' (C'.toTorus ((C'.pi (j + 1) hj').unionSites Y'))) :
    (E' (j + 1) hj').mixedAffineForm Φ'.c.hG a (idx C'.size o) F F' Y' z' =
      (E (j + 1) hj).mixedAffineForm Φ.c.hG a (idx C.size o) F F' Y z := by
  let L := readForms Φ.c.hG (sectionAt (n := C.size) C'.size o)
  have hr : Function.RightInverse (readForms Φ.c.hG (red hd)) L := by
    intro v
    funext i
    rcases i with ⟨μ, x⟩ | ⟨μ, x⟩
    · exact congrArg (fun y ↦ v (.inl (μ, y))) (red_sectionAt hd o x)
    · exact congrArg (fun y ↦ v (.inr (μ, y))) (red_sectionAt hd o x)
  have ht := (hag _ (isLocDomain_toTorus Φ'.D₀ hj' (Cubes.mem_domains.2 hy')) hsm).2
    _ (emb_mem_TL_inter Φ'.D₀ hj' hz')
  rw [him, hz] at ht
  let U := (C.pi (j + 1) hj).unionSites Y
  let U' := (C'.pi (j + 1) hj').unionSites Y'
  have he : (fun v ↦ E' (j + 1) hj' Y' (nearChart Φ'.c.hG a U' v) z') =ᶠ[𝓝 0]
      (fun v ↦ E (j + 1) hj Y (nearChart Φ.c.hG a U v) z) ∘ L := by
    filter_upwards [hmem', (L.continuous.tendsto' 0 0 (map_zero L)).eventually hmem]
      with v hv' hv
    have eq := pull_nearChart hc hd (Φ.D₀.ef_preimage_toTorus U)
      (Φ'.D₀.ef_preimage_toTorus U') hmap o hshort Φ.c.hG a v
    have h := ht _ hv
    rw [eq] at h
    specialize h hv'
    rw [regularTermFamily_apply Φ'.D₀ hj' E' hy' rfl (Φ'.D₀.ef_preimage_toTorus U') _ z' rfl,
      regularTermFamily_apply Φ.D₀ hj E hy rfl (Φ.D₀.ef_preimage_toTorus U) _ z rfl,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h
  unfold RegularFamily.mixedAffineForm
  rw [he.fderiv.fderiv_eq (𝕜 := ℂ), ContinuousLinearMap.fderiv_fderiv_comp_apply_of_rightInverse hr,
    map_zero]
  unfold L
  rw [readForms_const _ (Nat.le_of_dvd (NeZero.pos _) hd),
    readForms_const _ (Nat.le_of_dvd (NeZero.pos _) hd)]

local notation "T" C:arg m:arg =>
  CubeSystem.onTorus C (Scales.mT (CubeSystem.toScales C) + m) (Nat.le_add_right _ _)

section Classes

variable {j : ℕ} (hj : j + 1 ≤ C.k)
  (Φ : ∀ m : ℕ, StepFrame (T C m) G)
  (E : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RegularFamily N ((T C m).pi i hi) ((T C m).cells i hi))
  {𝒮 : ∀ m : ℕ, ∀ X, Set (RetainedSmallField.PairOn (N := N) (Φ m).D₀.toSeqDom X)}
  (hnear : ∀ m, ∀ X ∈ Cubes.domains ((T C m).pi (j + 1) hj).num,
    ∀ᶠ v in 𝓝 (0 : NearForms (T C m).size (Φ m).c.hG),
      pairOnEquiv ((Φ m).D₀.ef_preimage_toTorus (((T C m).pi (j + 1) hj).unionSites X))
        (nearChart (Φ m).c.hG (C.spacing 0) _ v) ∈
          𝒮 m ((T C m).toTorus (((T C m).pi (j + 1) hj).unionSites X)))
  (hag : ∀ m, Cover.AgreeOnClasses (S := (Φ m).D₀.toSeqDom)
    (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1)
    (C.isCover_onTorus_succ (a := m) (Φ m).D₀ (Φ (m + 1)).D₀) (j + 1) (𝒮 m) (𝒮 (m + 1))
    (regularTermFamily (Φ m).D₀ (E m) (j + 1))
    (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))
  (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T C m).pi (j + 1) hj).sites
    (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)

omit [ConnectedSpace G.carrier]
include hnear hag ho

/-- Equality on successive covers in a fixed box (Supplement `lem:cell-identity`), for the sets in
the box of radius `R` about the cell with `4 (R + 1)` below the number of cubes. The families agree
on classes `𝒮 m` which contain the pairs near the trivial pair. Both are assumed here: the agreement
is expected from [WL] `lem:infinite-volume`(ii), the pairs from Supplement
`lem:free-field-pairs`. -/
theorem affineCellTerm_succ_eq_of_subset_of_agreeOnClasses
    {R : ℕ} {X : Finset (Fin 4 → ℤ)}
    (hX : X ⊆ Fintype.piFinset fun μ ↦ Finset.Icc (b μ - R) (b μ + R)) {m : ℕ}
    (hR : 4 * (R + 1) < ((T C m).pi (j + 1) hj).num) :
    (E (m + 1) (j + 1) hj).affineCellTerm (Φ (m + 1)).c.hG (C.spacing 0) b o F F' X =
      (E m (j + 1) hj).affineCellTerm (Φ m).c.hG (C.spacing 0) b o F F' X := by
  let g := (T C m).pi (j + 1) hj
  let g' := (T C (m + 1)).pi (j + 1) hj
  let c := (T C m).cells (j + 1) hj
  let c' := (T C (m + 1)).cells (j + 1) hj
  let Y := X.image fun x ↦ idx g.num x
  let Y' := X.image fun x ↦ idx g'.num x
  have hd : (T C m).size ∣ (T C (m + 1)).size :=
    CubeSystem.size_dvd_size_onTorus (C := T C m) (Nat.le_succ _)
  have hs : g'.side = g.side := rfl
  have ht : c'.side = c.side := rfl
  have hdg := num_dvd_num hs hd
  have hm := cubeMap_criticalRegularPeriodReduction_of_subset hdg (X := box b R) (Subset.refl _)
    ((by omega : 2 * R + 1 < 4 * (R + 1)).trans hR)
  have hsub := image_subset_image (f := fun x ↦ idx g'.num x) hX
  have hb : idx g'.num b ∈ (box b R).image (fun x ↦ idx g'.num x) :=
    mem_image_of_mem _ (Fintype.mem_piFinset.2 fun μ ↦ mem_Icc.2 (by omega))
  have hiff : Y ∈ Cubes.domains g.num ∧ idx g.num b ∈ Y ↔
      Y' ∈ Cubes.domains g'.num ∧ idx g'.num b ∈ Y' := by
    rw [Cubes.mem_domains, Cubes.mem_domains, ← hm.isConn_image hsub, ← hm.mem_image hsub hb,
      image_red, red_idx]
  unfold RegularFamily.affineCellTerm
  dsimp only
  by_cases hy : Y' ∈ Cubes.domains g'.num ∧ idx g'.num b ∈ Y'
  case neg => rw [ite_eq_right hy, ite_eq_right (hiff.not.2 hy)]
  rw [ite_eq_left hy, ite_eq_left (hiff.2 hy)]
  have him : (g'.unionSites Y').image (red hd) = g.unionSites Y := by
    rw [image_unionSites_criticalRegularPeriodReduction hd hs, image_red hdg]
  have hmap : Set.MapsTo (red hd) (g'.unionSites Y') (g.unionSites Y) :=
    fun x hx ↦ him ▸ mem_image_of_mem _ hx
  have hshort : ∀ x ∈ g'.unionSites Y', 2 * dinf x (idx (T C (m + 1)).size o) < (T C m).size :=
    fun _ hx ↦ short_of_mem (g := g') hX (by
      rw [hs, mul_comm]
      exact (Nat.mul_lt_mul_of_pos_left hR g.side_pos).trans_eq g.side_mul_num) (ho _) hx
  let p := red (num_dvd_num ht hd)
  let Z := c.pointsIn (g.sites (idx g.num b))
  let Z' := c'.pointsIn (g'.sites (idx g'.num b))
  have hZ (z : c'.Idx) (hz : z ∈ Z') : c'.centre z ∈ g'.unionSites Y' :=
    mem_unionSites.2 ((mem_sites.1 (mem_pointsIn.1 hz)).symm ▸ hy.2)
  have hp : Set.BijOn p Z' Z := by
    have h := bijOn_pointsIn_sites (c := c) (c' := c') hd hs ht (idx g'.num b)
    rw [red_idx hdg] at h
    exact h (((CubeSystem.card_pointsIn_pi (C := T C m) hj _).trans
      (CubeSystem.card_pointsIn_pi (C := T C (m + 1)) hj _).symm).le)
  refine sum_nbij p hp.mapsTo hp.injOn hp.surjOn ?_
  intro z hz
  have hc : IsCover (Φ m).D₀.toSeqDom (Φ (m + 1)).D₀.toSeqDom 1 :=
    C.isCover_onTorus_succ (a := m) (Φ m).D₀ (Φ (m + 1)).D₀
  refine mixed_cover (C := T C m) (C' := T C (m + 1)) hj hj (Φ m) (Φ (m + 1)) hc hd
    (E m) (E (m + 1)) (hag m)
    (Cubes.mem_domains.1 (hiff.2 hy).1) (Cubes.mem_domains.1 hy.1) (mem_pointsIn.2 (hZ z hz))
    ?_ ?_ ?_ hmap o hshort _ F F'
    (hnear m _ (hiff.2 hy).1) (hnear (m + 1) _ hy.1)
  · exact (torCovT_emb (k := C.k) (m := C.mT + m) (m' := C.mT + (m + 1))
      C.L_pos rfl hd (coverMul hc) (c'.centre z)).trans
        (congrArg (T C m).emb (criticalRegularPeriodReduction_centre hd ht z))
  · apply small_projected_cells (S := (T C (m + 1)).toScales)
      (CubeSystem.le_of_le_k (C := T C (m + 1)) hj le_rfl) hX
    rw [← Scales.sp_mul_grid_num (S := (T C m).toScales)
      (CubeSystem.le_of_le_k (C := T C m) hj le_rfl), mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hR) (Lattices.sp_pos C.L_pos _)
  · refine (congrArg (Set.image (torCovT (coverMul hc)))
      (projected_cells (S := (T C (m + 1)).toScales)
        (CubeSystem.le_of_le_k (C := T C (m + 1)) hj le_rfl) X)).trans ?_
    refine Eq.trans ?_ (projected_cells (S := (T C m).toScales)
      (CubeSystem.le_of_le_k (C := T C m) hj le_rfl) X).symm
    exact (Set.image_image (torCovT (coverMul hc)) (projR _) _).trans
      (Set.image_congr fun x _ ↦ torCovT_projR (coverMul hc) x)

/-- Equality on all larger covers in a fixed box (Supplement `lem:cell-identity`): the threshold is
on the smaller cover only. The agreement on the classes `𝒮 m` and the pairs near the trivial pair
are assumed, as in `affineCellTerm_succ_eq_of_subset_of_agreeOnClasses`. -/
theorem affineCellTerm_eq_of_le_of_subset_of_agreeOnClasses
    {R : ℕ} {X : Finset (Fin 4 → ℤ)}
    (hX : X ⊆ Fintype.piFinset fun μ ↦ Finset.Icc (b μ - R) (b μ + R)) {m : ℕ}
    (hR : 4 * (R + 1) < ((T C m).pi (j + 1) hj).num) {m' : ℕ} (hle : m ≤ m') :
    (E m' (j + 1) hj).affineCellTerm (Φ m').c.hG (C.spacing 0) b o F F' X =
      (E m (j + 1) hj).affineCellTerm (Φ m).c.hG (C.spacing 0) b o F F' X := by
  induction m', hle using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    refine (affineCellTerm_succ_eq_of_subset_of_agreeOnClasses hj Φ E hnear hag b o ho F F'
      hX (hR.trans_le ?_)).trans ih
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.add_le_add_left hi C.mT) C.k) _))

/-- There is one function `H` of the finite sets `X` of integer cube indices such that, for each
`X`, the cell term on the cover `m` equals `H X` for all large `m` (Supplement `lem:cell-identity`,
first paragraph of the proof). The agreement on the classes `𝒮 m` and the pairs near the trivial
pair are assumed, as in `affineCellTerm_succ_eq_of_subset_of_agreeOnClasses`. -/
theorem exists_eventually_affineCellTerm_eq_of_agreeOnClasses :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ, ∀ X, ∀ᶠ m in atTop,
      (E m (j + 1) hj).affineCellTerm (Φ m).c.hG (C.spacing 0) b o F F' X = H X := by
  apply Classical.axiomOfChoice (r := fun X u ↦ ∀ᶠ m in atTop,
    (E m (j + 1) hj).affineCellTerm (Φ m).c.hG (C.spacing 0) b o F F' X = u)
  intro X
  obtain ⟨R, hX⟩ := exists_subset_piFinset_Icc b X
  refine eventuallyConst_iff_exists_eventuallyEq.1
    (eventuallyConst_atTop_nat.2 ⟨4 * (R + 1), fun m hm ↦ ?_⟩)
  apply affineCellTerm_succ_eq_of_subset_of_agreeOnClasses hj Φ E hnear hag b o ho F F' hX
  change 4 * (R + 1) < 2 * C.L ^ (C.mT + m + C.k - (C.eM + (j + 1)))
  have := Nat.lt_pow_self (n := C.mT + m + C.k - (C.eM + (j + 1))) C.one_lt_L
  have := C.eM_le_mT
  omega

end Classes

end CoreLean.WilsonLoop
