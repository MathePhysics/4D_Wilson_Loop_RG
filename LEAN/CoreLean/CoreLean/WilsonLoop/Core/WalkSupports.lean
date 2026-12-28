module

public import CoreLean.WilsonLoop.Core.StayMoves
public import CoreLean.WilsonLoop.Core.ComponentWeightBound

/-!
# The supports `Y(ι)^∼` of the walks

Core, `def:component-weight`(i), (iii): for a walk with the set `X`, `Y` is the union of the cubes of `π_n` which meet `X`, and the configuration `U_ι` is formed
on `Y^∼`.  The neighbourhood `^∼` of the torus and `Cubes.enlarge` of the indices describe the same sites, and with this the quadruples of the configurations
`U_ι` satisfy `IsStayMove` and, for a field in the axial gauge, `IsUncut` with trivial matrices.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid

/-- **The neighbourhood `^∼` on the torus and on the indices**: a fine site lies in the neighbourhood of a union of cubes of the grid of side `L^{e'}` if and
only if its cube is one of the cubes or touches one of them. -/
theorem DomainSeq.fineSet_tilde_toTorus {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {e' : ℕ} (he' : e' ≤ S.mT + S.k)
    (C : Finset (S.grid e' he').Idx) :
    RetainedSmallField.fineSet D.toSeqDom (tilde D.toSeqDom (sp S.L S.k e') (S.toTorus ((S.grid e' he').unionSites C))) =
      Site.cast D.size_eq_N0 '' ((S.grid e' he').unionSites (Cubes.enlarge C) : Set (Site S.size)) := by
  have hpos : Fact (0 < ellT S.L S.mT) := ⟨by unfold ellT; have := S.L_pos; positivity⟩
  have hη : 0 < eta S.L S.k := eta_pos S.L_pos
  have hspe : sp S.L S.k e' = ((S.L ^ e' : ℕ) : ℝ) * eta S.L S.k := sp_eq_natCast_mul_eta _ _ _
  have hodd : ∃ a, S.L ^ e' = 2 * a + 1 := S.odd_L.pow
  -- two cubes touch on the torus if and only if their indices touch
  have htouch : ∀ i i' : (S.grid e' he').Idx, Touch D.toSeqDom (sp S.L S.k e') (S.emb ((S.grid e' he').centre i)) (S.emb ((S.grid e' he').centre i')) ↔
      Cubes.Touch i i' := fun i i' => by
    refine (CubeGeometry.cells_touch_iff (c := S.emb ((S.grid e' he').centre i)) (c' := S.emb ((S.grid e' he').centre i'))).trans ?_
    rw [Scales.norm_emb_sub, hspe, mul_le_mul_iff_left₀ hη, Nat.cast_le]
    constructor
    · intro h
      have h1 : Cubes.Near 1 ((S.grid e' he').cubeOf ((S.grid e' he').centre i)) i' := near_cubeOf_iff_dinf_centre_le.2 (by
        rw [dinf_comm]
        have : (S.grid e' he').side = S.L ^ e' := rfl
        omega)
      rwa [cubeOf_centre] at h1
    · intro h
      obtain ⟨x, hx, y, hy, hxy⟩ := (S.grid e' he').exists_dinf_le_one_of_touch h
      have h1 := mem_siteBox.1 (sites_subset_siteBox i hx)
      have h2 := mem_siteBox.1 (sites_subset_siteBox i' hy)
      have h3 := dinf_triangle ((S.grid e' he').centre i') y x
      have h4 := dinf_triangle ((S.grid e' he').centre i') x ((S.grid e' he').centre i)
      rw [dinf_comm] at h2
      rw [dinf_comm y x] at h3
      have : (S.grid e' he').side = S.L ^ e' := rfl
      obtain ⟨a, ha⟩ := hodd
      omega
  have hself : ∀ i ∈ C, i ∈ Cubes.enlarge C := fun i hi => Cubes.subset_enlarge C hi
  ext x'
  obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
  have hef : D.toSeqDom.ef (x.cast D.size_eq_N0) = S.emb x := by rw [D.ef_eq_emb, Site.cast_symm_cast]
  rw [(Site.cast_injective D.size_eq_N0).mem_set_image]
  rw [Finset.mem_coe, mem_unionSites]
  refine (Iff.of_eq (congrArg (fun z => z ∈ tilde D.toSeqDom (sp S.L S.k e') (S.toTorus ((S.grid e' he').unionSites C))) hef)).trans ?_
  constructor
  · rintro (h | h)
    · exact hself _ (mem_unionSites.1 (Scales.emb_mem_toTorus.1 h))
    · obtain ⟨c', ⟨hc', c, ⟨hc, hcY⟩, hcc'⟩, hx⟩ := mem_iUnion₂.1 h
      obtain ⟨i', rfl⟩ := (Scales.mem_lat_iff_exists_centre S he').1 hc'
      obtain ⟨i, rfl⟩ := (Scales.mem_lat_iff_exists_centre S he').1 hc
      have h1 : i ∈ C := by
        have h2 := mem_unionSites.1 (Scales.emb_mem_toTorus.1 (hcY ((Scales.emb_mem_cell_centre_iff he').2 (centre_mem_sites i))))
        rwa [cubeOf_centre] at h2
      rw [mem_sites.1 ((Scales.emb_mem_cell_centre_iff he').1 hx)]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, h1, (htouch i i').1 hcc'⟩
  · intro h
    obtain ⟨-, i, hi, hii⟩ := Finset.mem_filter.1 h
    refine Or.inr (mem_iUnion₂.2 ⟨S.emb ((S.grid e' he').centre ((S.grid e' he').cubeOf x)),
      ⟨(Scales.mem_lat_iff_exists_centre S he').2 ⟨_, rfl⟩, S.emb ((S.grid e' he').centre i),
        ⟨(Scales.mem_lat_iff_exists_centre S he').2 ⟨_, rfl⟩, ?_⟩, (htouch _ _).2 hii⟩, (Scales.emb_mem_cell_centre_iff he').2 (mem_sites_cubeOf x)⟩)
    rw [Scales.toTorus_unionSites]
    exact subset_biUnion_of_mem (u := fun i => cell (sp S.L S.k e') (S.emb ((S.grid e' he').centre i))) hi

/-- The indices of the cubes of `π_n` which meet a set of fine sites. -/
def DomainSeq.meetingCubes {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hg : e + n ≤ S.mT + S.k)
    (X : Set (Site (SequenceAverages.N0 D.toSeqDom))) : Finset (S.grid (e + n) hg).Idx := by
  classical exact Finset.univ.filter fun c => ∃ x : Site S.size, x.cast D.size_eq_N0 ∈ X ∧ (S.grid (e + n) hg).cubeOf x = c

/-- **The support `Y^∼` of a walk with the set `X`** (Core, `def:component-weight`(iii)). -/
def DomainSeq.walkSupport {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hg : e + n ≤ S.mT + S.k)
    (X : Set (Site (SequenceAverages.N0 D.toSeqDom))) : Finset (Site S.size) :=
  (S.grid (e + n) hg).unionSites (Cubes.enlarge (D.meetingCubes hg X))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- The configuration `U_ι(F)` of `def:component-weight`(iii), (v) for a walk with the set `X`, as a configuration of the fine lattice. -/
def DomainSeq.walkField {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hg : e + n ≤ S.mT + S.k) (F : GField G S.size) (X : Set (Site (SequenceAverages.N0 D.toSeqDom))) :
    Config N (SequenceAverages.N0 D.toSeqDom) :=
  ((D.transportedMinimiser P (D.walkSupport hg X) n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).toConfig.cast
    D.size_eq_N0

/-- **The quadruples of the configurations `U_ι(F)`** (Core, `lem:component-weight`, "The configurations `U_ι`", and (iv), move (1)): if `F` is regular with the
constant `α` and in the axial gauge on the supports of the walks which stay in the neighbourhood of a component, and these supports lie in `Ω_n`, the
quadruples of `U_ι(F)` are reached by moves of the cost `C α`, and the walks are uncut for `F`, with the transports `1`. -/
theorem MinimiserConstants.exists_isStayMove_isUncut [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ → eMc + 5 ≤ e →
      10 * D.toSeqDom.L ^ D.toSeqDom.mM < D.toSeqDom.L ^ D.toSeqDom.mT →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD), 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < f.cGam' → f.cGam' ≤ f.cGam → f.cGam ≤ f.cE → f.cE ≤ f.ccube → f.ccube ≤ 1 / 48 → 0 < γ → 0 < f.β → f.β < 1 →
    ∀ (hg : e + n ≤ S.mT + S.k) {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₀ →
      ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * α) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * α) ≤ f.cGam' / 2 →
      64 * (S.L : ℝ) ^ 6 * α ≤ γ → α ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (f.cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → C₀ * α < c →
    ∀ (Sb : Set (Bd D.toSeqDom n)) {κc : Type*} (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))),
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    let F₀ : Config N (SequenceAverages.N0 D.toSeqDom) := F.toConfig.cast D.size_eq_N0
    let Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N := ⟨F₀, 0, 0, current (PairConcrete.aC D.toSeqDom) hG F₀⟩
    let Ψ : A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun ι =>
      ⟨D.walkField P hn hg F (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg F (A.outerω Sb ι).X)⟩
    A.IsStayMove Sb Yc Φ Ψ (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) ∧
      ∀ Y, A.IsUncut Sb Yc Y Φ Ψ (fun _ _ => 1) (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) 0 := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H⟩ := MinimiserConstants.exists_stayMove hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := H K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, HL⟩ := HK eMc heMc
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ heMe hmT rM f mw hmw hC γ CD ΩD _ A h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg F α hα hαc
    n1 n2 n3 n4 c hc hCc Sb κc Yc hY F₀ Φ Ψ
  have key : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X →
      WalkFamilies.Admissible A.hD f.RW (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι) ∧
        WalkMove A.hD f.RW hG (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ (Ψ ι)
          (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) := fun ι X hX => by
    obtain ⟨h1, h2, h3⟩ := hY ι X hX
    obtain ⟨_, _, _, h4, h5⟩ := HL hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ heMe hmT mw f.RW hmw A.size h126 hC A.hM A.hR A.hD f.ccube f.cE f.cGam f.cGam'
      γ f.β f.RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 A.loc hg (Y := (S.grid (e + n) hg).unionSites (D.meetingCubes hg (A.outerω Sb ι).X))
      (W := D.walkSupport hg (A.outerω Sb ι).X) (isUnion_unionSites _) (isUnion_unionSites _)
      (by rw [D.gridSide_toSeqDom]; exact D.fineSet_tilde_toTorus hg _)
      (fun y hy z hz => by
        have h6 := (S.grid (e + n) hg).distGE_unionSites (r := 1) (X := D.meetingCubes hg (A.outerω Sb ι).X) (Y := (Cubes.enlarge (D.meetingCubes hg (A.outerω Sb ι).X))ᶜ)
          (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) y hy z
          (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => hz (mem_unionSites.2 h7)))
        rw [one_mul] at h6
        exact h6.trans (Nat.sub_le _ _))
      h1 hα hαc h2 h3 n1 n2 n3 n4 c hc hCc (A.outerω Sb ι).X
      (fun x' hx' => by
        obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
        exact ⟨x, mem_unionSites.2 (by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx', rfl⟩), rfl⟩)
    exact ⟨h4, h5⟩
  refine ⟨fun ι X hX => (key ι X hX).2, fun Y ι X _ hX => ⟨(key ι X hX).1, (key ι X hX).2, fun x _ Z => ?_⟩⟩
  have h1 : Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) Z = Z := by simp only [Ad, Units.val_one, inv_one, one_mul, mul_one]
  rw [inv_one, h1, sub_self, norm_zero, zero_mul]
  exact ⟨le_rfl, le_rfl⟩

end WilsonLoop

end CoreLean

end
