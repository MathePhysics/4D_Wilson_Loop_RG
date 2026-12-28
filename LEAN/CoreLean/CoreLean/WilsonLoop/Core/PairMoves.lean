module

public import CoreLean.WilsonLoop.Core.WalkMoveMoved
public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.LR3

/-!
# The move to the quadruple of a pair on the support of a walk

Core, `lem:component-weight`(iv), proof, "The three moves", the move (3), for a walk whose support `N = Y(ι)^∼` lies in `Ω_n`: from the quadruple of the gauge field `U`
with its current to that of the pair `(e^{ia₀A'}U, D^*K + Dψ + p)`. The bonds of the walk are interior bonds of a neighbourhood of `Y(ι)` which consists of smaller cubes
(`exists_walkMove_pair_reblock`), so that the third entry is the one of `lem:argument-admissible`(ii) at all of them.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages LatticePaths
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Blocks DomainSeq WalkFamilies CubeGrid

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- The neighbourhood `^∼` of a union of cubes, on the torus: every cube of it has its centre at a fine site. -/
theorem DomainSeq.tilde_toTorus_subset (D : DomainSeq S e he R) {e' : ℕ} (he' : e' ≤ S.mT + S.k) (C : Finset (S.grid e' he').Idx) :
    tilde D.toSeqDom (sp S.L S.k e') (S.toTorus ((S.grid e' he').unionSites C)) ⊆ S.toTorus ((S.grid e' he').unionSites (Cubes.enlarge C)) := by
  rintro z (h | h)
  · exact Scales.toTorus_mono (fun x hx => mem_unionSites.2 (Cubes.subset_enlarge C (mem_unionSites.1 hx))) h
  · obtain ⟨c', ⟨hc', hh⟩, hz⟩ := mem_iUnion₂.1 h
    obtain ⟨i', rfl⟩ := (Scales.mem_lat_iff_exists_centre S he').1 hc'
    have h1 : ((S.grid e' he').centre i').cast D.size_eq_N0 ∈
        RetainedSmallField.fineSet D.toSeqDom (tilde D.toSeqDom (sp S.L S.k e') (S.toTorus ((S.grid e' he').unionSites C))) := by
      change D.toSeqDom.ef _ ∈ tilde D.toSeqDom (sp S.L S.k e') (S.toTorus ((S.grid e' he').unionSites C))
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      exact Or.inr (mem_iUnion₂.2 ⟨_, ⟨hc', hh⟩, (Scales.emb_mem_cell_centre_iff he').2 (centre_mem_sites i')⟩)
    rw [D.fineSet_tilde_toTorus he' C] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    obtain rfl := Site.cast_injective _ hxe
    have h2 := mem_unionSites.1 hx
    rw [cubeOf_centre] at h2
    rw [Scales.toTorus_unionSites]
    exact mem_iUnion₂.2 ⟨i', h2, hz⟩

/-- The bonds with both ends in `X ⊆ Y` are interior bonds of every set which contains the sites within two steps of `Y`. -/
theorem DomainSeq.isInteriorBond_of_dinf (D : DomainSeq S e he R) {Y Y₁ : Finset (Site S.size)} (hY₁ : ∀ y ∈ Y, ∀ x, dinf y x ≤ 2 → x ∈ Y₁)
    {X : Set (Site (SequenceAverages.N0 D.toSeqDom))} (hXY : X ⊆ Site.cast D.size_eq_N0 '' (Y : Set (Site S.size))) :
    ∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond D.toSeqDom (Site.cast D.size_eq_N0 '' (Y₁ : Set (Site S.size))) μ x := by
  have hY2 : ∀ y ∈ Y, ∀ x : Site S.size, dinf y x ≤ 2 → x.cast D.size_eq_N0 ∈ Site.cast D.size_eq_N0 '' (Y₁ : Set (Site S.size)) :=
    fun y hy x hx => ⟨x, hY₁ y hy x hx, rfl⟩
  have hunit : ∀ (x : Site S.size) (μ : Fin 4), dinf x (x + unit _ μ) ≤ 1 ∧ dinf x (x - unit _ μ) ≤ 1 := fun x μ => by
    have h1 : ∀ y : Site S.size, dinf y (y + unit _ μ) ≤ 1 := fun y => by simpa only [one_smul] using RetainedSmallField.dinf_add_nsmul_unit_le y 1 μ
    refine ⟨h1 x, ?_⟩
    have h2 := h1 (x - unit _ μ)
    rwa [sub_add_cancel, dinf_comm] at h2
  intro μ x' hx' hx''
  obtain ⟨x, hx, rfl⟩ := hXY hx'
  have c1 : ∀ (y : Site S.size) (ν : Fin 4), y.cast D.size_eq_N0 + unit _ ν = (y + unit _ ν).cast D.size_eq_N0 := fun y ν => (Site.cast_add_unit _ y ν).symm
  have c2 : ∀ (y : Site S.size) (ν : Fin 4), y.cast D.size_eq_N0 - unit _ ν = (y - unit _ ν).cast D.size_eq_N0 := fun y ν => by
    rw [sub_eq_iff_eq_add, c1, sub_add_cancel]
  have d0 : dinf x x ≤ 2 := by rw [dinf_self]; omega
  have d1 : ∀ ν, dinf x (x + unit _ ν) ≤ 2 := fun ν => (hunit x ν).1.trans (by omega)
  have d2 : ∀ ν, dinf x (x - unit _ ν) ≤ 2 := fun ν => (hunit x ν).2.trans (by omega)
  have d3 : ∀ ν ρ, dinf x (x + unit _ ν + unit _ ρ) ≤ 2 := fun ν ρ => (dinf_triangle _ (x + unit _ ν) _).trans (Nat.add_le_add (hunit x ν).1 (hunit _ ρ).1)
  have d4 : ∀ ν ρ, dinf x (x - unit _ ν + unit _ ρ) ≤ 2 := fun ν ρ => (dinf_triangle _ (x - unit _ ν) _).trans (Nat.add_le_add (hunit x ν).2 (hunit _ ρ).1)
  refine ⟨⟨hY2 x hx x d0, by rw [c1]; exact hY2 x hx _ (d1 μ)⟩, fun ν _ => ⟨⟨hY2 x hx x d0, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · rw [c1]; exact hY2 x hx _ (d1 μ)
  · rw [c1]; exact hY2 x hx _ (d1 ν)
  · rw [c1, c1]; exact hY2 x hx _ (d3 μ ν)
  · rw [c2]; exact hY2 x hx _ (d2 ν)
  · rw [c2, c1]; exact hY2 x hx _ (d4 ν μ)
  · rw [c2, c1, sub_add_cancel]; exact hY2 x hx x d0
  · rw [c2, c1, c1, show x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ by abel]; exact hY2 x hx _ (d1 μ)

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The move (3)** (see the module documentation). `Y` is a union of cubes of `π_n`, and `N ⊆ Ω_n` contains every site within the side of a cube of `Y`. -/
theorem exists_pairMove [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (_ : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ → 2 ≤ e →
    ∀ (hg : e + n ≤ S.mT + S.k) {Y W : Finset (Site S.size)}, (S.grid (e + n) hg).IsUnion Y → (∀ y ∈ Y, ∀ z ∉ W, S.L ^ (e + n) ≤ dinf y z) → W ⊆ D.Ω n →
    ∀ {F : GField G S.size} {α : ℝ}, 0 < α → SupportField.restrict W F ∈ regularFields D W hG α →
    let T := D.toSeqDom
    10 * T.L ^ T.mM < T.L ^ T.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq T n).mM), (20 + 2 * RW) * T.L * T.L ^ mw ≤ T.L ^ (e - 1) → 6 * T.L * (21 * T.L) * T.L ^ m₁ ≤ T.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq T n) mw) (hM : 12 ≤ (walkSeq T n mw hmw hC).L ^ (walkSeq T n mw hmw hC).mM)
      (hR : 12 * (walkSeq T n mw hmw hC).L ≤ (walkSeq T n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq T n mw hmw hC).L (walkSeq T n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq T n mw hmw hC) hM hR ΩD) [Fact (T.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β βd : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 →
    IsLocalDomains G (QGamXT (S := walkSeq T n mw hmw hC) (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) →
      ((2 * RW + 20) * T.L * (T.L : ℝ) ^ mw + 2 * (T.L : ℝ) ^ m₁) * ((T.L : ℝ) ^ 3 * α) ≤ c5' →
      2 * (T.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * T.L * (T.L : ℝ) ^ mw + 2 * (T.L : ℝ) ^ m₁) * ((T.L : ℝ) ^ 3 * α) ≤ cGam' / 2 →
    ∀ c : ℝ, c = min cGam' γ / (64 * (T.L : ℝ) ^ 3) →
    let F₀ : Config N (SequenceAverages.N0 T) := F.toConfig.cast D.size_eq_N0
    ∀ (A' : Form1 N (SequenceAverages.N0 T)) (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T)) (p : Form1 N (SequenceAverages.N0 T))
      (n' γ₀ : ℝ), 0 ≤ n' → 0 ≤ γ₀ →
      (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) → (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing T x * ‖fun μ => A' μ x‖ +
        vectorBlockSpacing T x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC T) F₀ A' q x‖ ≤ n') →
      LocalSizeAt (S := T) (S.toTorus W) F₀ βd γ₀ K ψ p → (T.L : ℝ) ^ 3 * α + n' + γ₀ < c →
    ∀ X ⊆ Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)),
    let V : Config N (SequenceAverages.N0 T) := AverageHolo.moveC F₀ (PairConcrete.aC T • A')
    WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
      (⟨V, K, ψ, pairRemainder T Set.univ F₀ V K ψ p⟩ : Quad (walkSeq T n mw hmw hC) N) ∧
    WalkMove (S := walkSeq T n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
      ⟨F₀, 0, 0, current (PairConcrete.aC T) hG F₀⟩ ⟨V, K, ψ, pairRemainder T Set.univ F₀ V K ψ p⟩ (2 / (c / ((T.L : ℝ) ^ 3 * α + n' + γ₀))) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, HW⟩ := exists_walkMove_pair_reblock (N := N) G hG G.isClosed_mats G.isConnected_carrier (SeqDom.torus L hLo (by omega)) hL28
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S hSL e he R _ D n hn hΩ he1 hg Y W hY hdist hWΩ F α hα hFr T hmT mw RW hmw hsz h126 hC hM hR ΩD hD _ ccube cE cGam cGam' γ β βd RX hc0 hc1 hc2 hc3 hc48 hγ
    hβ hββ hβd hloc n1 n2 c hc F₀ A' K ψ p n' γ₀ hn' hγ₀ hA hK hψ hp hKa hAb hLS hlt X hXY V
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  -- the neighbourhoods which consist of cubes of side `s = L^{e-1+n}`
  have hg₁ : e - 1 + n ≤ S.mT + S.k := by omega
  set s : ℕ := S.L ^ (e - 1 + n)
  have hside : (S.grid (e - 1 + n) hg₁).side = s := rfl
  have h3s : 3 * s ≤ S.L ^ (e + n) := by
    rw [show e + n = e - 1 + n + 1 by omega, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h3L
  have hs1 : 1 ≤ s := pow_pos S.L_pos _
  have hY₁ : (S.grid (e - 1 + n) hg₁).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  set C := (S.grid (e - 1 + n) hg₁).inner Y with hCdef
  have hCY : (S.grid (e - 1 + n) hg₁).unionSites C = Y := isUnion_iff.1 hY₁
  set Y₁ : Finset (Site S.size) := (S.grid (e - 1 + n) hg₁).unionSites (Cubes.enlarge C) with hY₁d
  set Y₂ : Finset (Site S.size) := (S.grid (e - 1 + n) hg₁).unionSites (Cubes.enlarge (Cubes.enlarge C)) with hY₂d
  have hY₁₂ : Y₁ ⊆ Y₂ := fun x hx => mem_unionSites.2 (Cubes.subset_enlarge _ (mem_unionSites.1 hx))
  have hside₁ : gridSide T (T.L ^ (e - 1)) n = sp S.L S.k (e - 1 + n) := D.gridSide_toSeqDom_pow (e - 1) n
  have hY₂W : Y₂ ⊆ W := fun x hx => by
    by_contra h
    obtain ⟨i, hi, hix⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hx)
    obtain ⟨j, hj, hji⟩ := Cubes.mem_enlarge.1 hi
    have h1 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.Near.symm (r := 1) hix)
    have h2 : dinf ((S.grid (e - 1 + n) hg₁).centre i) ((S.grid (e - 1 + n) hg₁).centre j) ≤ ((S.grid (e - 1 + n) hg₁).side - 1) / 2 + (S.grid (e - 1 + n) hg₁).side * 1 :=
      near_cubeOf_iff_dinf_centre_le.1 (by rw [cubeOf_centre]; exact Cubes.Near.symm (r := 1) hji)
    have h3 := hdist _ (mem_inner.1 hj (centre_mem_sites j)) x h
    have h4 := dinf_triangle x ((S.grid (e - 1 + n) hg₁).centre i) ((S.grid (e - 1 + n) hg₁).centre j)
    rw [dinf_comm] at h3
    rw [hside] at h1 h2
    omega
  have hY2 : ∀ y ∈ Y, ∀ x : Site S.size, dinf y x ≤ 2 → x ∈ Y₁ := fun y hy x hx => by
    by_contra h
    have h6 := (S.grid (e - 1 + n) hg₁).distGE_unionSites (r := 1) (X := C) (Y := (Cubes.enlarge C)ᶜ)
      (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) y (hCY.symm ▸ hy) x
      (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => h (mem_unionSites.2 h7)))
    have h7 : S.L ^ 1 ≤ s := Nat.pow_le_pow_right S.L_pos (by omega)
    rw [one_mul, hside] at h6
    rw [pow_one] at h7
    omega
  have hXi := D.isInteriorBond_of_dinf hY2 hXY
  have hYf : ∀ Z : Finset (Site S.size), RetainedSmallField.fineSet T (S.toTorus Z) = Site.cast D.size_eq_N0 '' (Z : Set (Site S.size)) := D.ef_preimage_toTorus
  have hYW₂ : RetainedSmallField.fineSet T (tilde T (gridSide T (T.L ^ (e - 1)) n) (S.toTorus Y₁)) = Site.cast D.size_eq_N0 '' (Y₂ : Set (Site S.size)) := by
    rw [hside₁]; exact D.fineSet_tilde_toTorus hg₁ _
  have hsubW : ∀ {x : Site (SequenceAverages.N0 T)}, x ∈ Site.cast D.size_eq_N0 '' (Y₂ : Set (Site S.size)) → x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) :=
    fun hx => image_mono (Finset.coe_subset.2 hY₂W) hx
  -- the field is regular in the units of the sequence on the support
  have hWn : ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), x ∈ T.toDomSeq.Ω n := by
    rintro _ ⟨x, hx, rfl⟩
    refine T.mem_toDomSeq_Ω.2 ?_
    rw [D.ef_eq_emb, Site.cast_symm_cast]
    exact D.emb_mem_toSeqDom_Ω.2 (hWΩ hx)
  have hΩT : T.Ω (n + 2) = ∅ := by
    show S.toTorus (D.Ω (n + 2)) = ∅
    rw [hΩ, Scales.toTorus_empty]
  have hsn : 0 < sp T.L T.k n := Lattices.sp_pos T.Lpos n
  set F₁ : Config N (SequenceAverages.N0 T) := ((SupportField.restrict W F).extend 1).toConfig.cast D.size_eq_N0 with hF₁
  have hBd : RetainedBaseFieldBounds (S := T) hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) F₁ α := by
    have h1 := ((supportedRegularField_toSupported_iff (D := D) hG α _ hα.le).2 hFr).2
    rwa [SupportField.supportedConfigValue_toSupported] at h1
  have hFF : ∀ ν y, y ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) → y + unit _ ν ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) → F₀ ν y = F₁ ν y := by
    rintro ν _ ⟨x, hx, rfl⟩ hy'
    rw [← Site.cast_add_unit] at hy'
    obtain ⟨x', hx', he⟩ := hy'
    obtain rfl := Site.cast_injective _ he
    rw [hF₁]
    show Config.cast _ _ _ _ = Config.cast _ _ _ _
    rw [Config.cast_apply_cast, Config.cast_apply_cast]
    exact (congrArg (fun g : G.carrier => (g : GLN)) (SupportField.extend_of_mem 1 (SupportField.restrict W F) (μ := ν) (x := x) (mem_bondsIn.2 ⟨hx, hx'⟩))).symm
  have hFG : ∀ μ x, F₀ μ x ∈ G.carrier := by
    change ∀ μ x, (Config.cast D.size_eq_N0 _) μ x ∈ G.carrier
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hP : ∀ μ ν x, PlaqIn (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) μ ν x →
      hs ((plaq F₀ μ ν x : Mat) - 1) ≤ (T.L : ℝ) ^ 3 * α * (a0 T / vectorBlockSpacing T x) ^ 2 := fun μ ν x hx => by
    have h1 := (hBd n hnk).1 μ ν x ⟨⟨hx.1, hWn _ hx.1⟩, ⟨hx.2.1, hWn _ hx.2.1⟩, ⟨hx.2.2.1, hWn _ hx.2.2.1⟩, ⟨hx.2.2.2, hWn _ hx.2.2.2⟩⟩
    have h2 : plaq F₀ μ ν x = plaq F₁ μ ν x := by
      rw [plaq_eq, plaq_eq, hFF μ x hx.1 hx.2.1, hFF ν _ hx.2.1 hx.2.2.2, hFF ν x hx.1 hx.2.2.1, hFF μ _ hx.2.2.1 (by rw [add_right_comm]; exact hx.2.2.2)]
    rw [h2]
    refine h1.trans ?_
    have hv0 := vectorBlockSpacing_pos T x
    have h3 : a0 T / sp T.L T.k n ≤ T.L * (a0 T / vectorBlockSpacing T x) := by
      rw [mul_div_assoc', div_le_div_iff₀ hsn hv0]
      calc a0 T * vectorBlockSpacing T x ≤ a0 T * (T.L * sp T.L T.k n) := mul_le_mul_of_nonneg_left (spacing_mem_of_mem T hΩT (hWn _ hx.1)).2 (a0_pos T).le
        _ = T.L * a0 T * sp T.L T.k n := by ring
    calc α * (a0 T / sp T.L T.k n) ^ 2 ≤ α * (T.L * (a0 T / vectorBlockSpacing T x)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (a0_pos T).le hsn.le) h3 2) hα.le
      _ = (T.L : ℝ) ^ 2 * (α * (a0 T / vectorBlockSpacing T x) ^ 2) := by ring
      _ ≤ (T.L : ℝ) ^ 3 * (α * (a0 T / vectorBlockSpacing T x) ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity)
      _ = _ := by ring
  have hJ : ∀ μ x, IsInteriorBond T (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) μ x →
      vectorBlockSpacing T x ^ 3 * ‖current (PairConcrete.aC T) hG F₀ μ x‖ ≤ (T.L : ℝ) ^ 3 * α := fun μ x hx => by
    have h1 := (hBd n hnk).2 μ x ⟨hx.1.1, hWn _ hx.1.1⟩ ⟨hx.1.2, hWn _ hx.1.2⟩ fun ν hν =>
      ⟨⟨(hx.2 ν hν).1.1, (hx.2 ν hν).1.2.2.1, (hx.2 ν hν).1.2.1, by rw [add_right_comm]; exact (hx.2 ν hν).1.2.2.2⟩,
        ⟨(hx.2 ν hν).2.1, (hx.2 ν hν).2.2.2.1, (hx.2 ν hν).2.2.1, by rw [add_right_comm]; exact (hx.2 ν hν).2.2.2.2⟩⟩
    rw [current_eq_of_interior T hG hFF hx]
    calc vectorBlockSpacing T x ^ 3 * ‖current (PairConcrete.aC T) hG F₁ μ x‖ ≤ (T.L * sp T.L T.k n) ^ 3 * (α / sp T.L T.k n ^ 3) :=
          mul_le_mul (pow_le_pow_left₀ (vectorBlockSpacing_pos T x).le (spacing_mem_of_mem T hΩT (hWn _ hx.1.1)).2 3) h1 (norm_nonneg _) (by positivity)
      _ = (T.L : ℝ) ^ 3 * α := by field_simp
  have hInt : ∀ {Z Z' : Set (Site (SequenceAverages.N0 T))} {μ x}, Z ⊆ Z' → IsInteriorBond T Z μ x → IsInteriorBond T Z' μ x := fun hZ hx =>
    ⟨⟨hZ hx.1.1, hZ hx.1.2⟩, fun ν hν => ⟨⟨hZ (hx.2 ν hν).1.1, hZ (hx.2 ν hν).1.2.1, hZ (hx.2 ν hν).1.2.2.1, hZ (hx.2 ν hν).1.2.2.2⟩,
      ⟨hZ (hx.2 ν hν).2.1, hZ (hx.2 ν hν).2.2.1, hZ (hx.2 ν hν).2.2.2.1, hZ (hx.2 ν hν).2.2.2.2⟩⟩⟩
  -- the set in the torus of the sequence, on which the intersection with the whole torus is removed
  obtain ⟨Yt, hYt⟩ : ∃ Y : Set (Tor (ellT T.L T.mT)), Y = S.toTorus Y₁ := ⟨_, rfl⟩
  have HW' := HW T n hSL (Nat.lt_of_succ_le hn) hΩT hmT (e - 1) mw RW (Nat.sub_le e 1) hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β βd RX
    hc0 hc1 hc2 hc3 hc48 hγ hβ hββ hβd Yt (by rw [hYt, hside₁]; exact (D.isCubeUnion_toTorus_iff hg₁).2 (isUnion_unionSites _)) Set.univ
    (isWalkSupport_univ _ _ _ _ _)
  simp only [latSupport_univ, Set.inter_univ] at HW'
  subst hYt
  obtain ⟨hadm, hmove⟩ := HW' F₀ A' K ψ p
    ((T.L : ℝ) ^ 3 * α) n' γ₀ (by positivity) hn' hγ₀ (by positivity) hFG hA hK hψ hp hKa
    (fun μ ν x _ hx => by
      rw [hYW₂] at hx
      exact hP μ ν x ⟨hsubW hx.1, hsubW hx.2.1, hsubW hx.2.2.1, hsubW hx.2.2.2⟩)
    (fun μ x hx => by
      rw [hYW₂] at hx
      exact hJ μ x (hInt (fun _ h => hsubW h) hx))
    (fun x hx => by
      rw [hYf] at hx
      exact hAb x (hsubW (image_mono (Finset.coe_subset.2 hY₁₂) hx)))
    (LocalSizeAt.mono (by rw [hside₁]; exact (D.tilde_toTorus_subset hg₁ _).trans (Scales.toTorus_mono hY₂W)) (hβ.le.trans hββ) hLS) n1 n2 c hc hlt X
    (by rw [hYf]; exact hXY.trans (image_mono (Finset.coe_subset.2 fun x hx => hY2 x hx x (by rw [dinf_self]; omega))))
    (fun μ x hx hx' => by rw [hYf]; exact hXi μ x hx hx')
  -- the third entry on the bonds of the walk
  have hEq : (⟨V, K, ψ, pairRemainder T Set.univ F₀ V K ψ p⟩ : Quad (walkSeq T n mw hmw hC) N).EqOn
      ⟨V, K, ψ, pairRemainder T (RetainedSmallField.fineSet T (S.toTorus Y₁)) F₀ V K ψ p⟩ X :=
    ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨rfl, by
      have h1 := hXi μ x hx hx'
      rw [← hYf] at h1
      change pairRemainder T Set.univ F₀ V K ψ p μ x = pairRemainder T (RetainedSmallField.fineSet T (S.toTorus Y₁)) F₀ V K ψ p μ x
      unfold pairRemainder
      rw [ite_eq_left h1, ite_eq_left (hInt (subset_univ _) h1)]⟩, fun _ _ _ _ _ _ _ => rfl⟩
  exact ⟨GridMaps.admissible_of_eqOn hloc (Quad.EqOn.symm hEq) hadm, hmove.congr hloc ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ hEq⟩

end WilsonLoop

end CoreLean

end
