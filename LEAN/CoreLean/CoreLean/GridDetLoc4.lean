import CoreLean.GridDetLoc3

/-! # `cor:determinant-locality`

For a polymer `X` of `π_{n+1}` whose fine sites form the set of the grid map, the term `E'^d(τX)` of the second setting
at a quadruple which agrees on `τ(X)` with the transport of `Φ` equals `E^d(X)` at `Φ` (`WGrid.determinant_locality`).
The cells of `X` other than `k_b` correspond to those of `τX` other than `k_{τb}` (`WGrid.cellEquiv`); the corner values
of the functions `t ↦ l_b(1_{σ(X,b)}t)` correspond (`lb_corner`), so that their terms at `σ(X, b)` agree
(`term_eq_of_corners`, `WGrid.term_lbMap`); the bonds whose second end leaves `X`, respectively `τX`, contribute
nothing (`lb_zero_of_end`), and the others correspond under `b ↦ τb`. The `W`-versions (`WGrid.term_lbMapW`,
`WGrid.determinant_localityW`) ask the admissibility only on sets `W`, `W'` which contain `X(ω)` for the walks with `X⁺(ω)`
in the cells of `X`, respectively of `τ(X)`, such as the core's `X⁻`; the statements at `W = X` are their corollaries. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages WalkLocal LatticePaths SequenceIndex
  BlockFormDirichlet.LayerBump ParamWalks ParamExp JacReal JacZ

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- **The cells of `X` other than `k_b` correspond to the cells of `τX` other than `k_{τb}`.** -/
def cellEquiv {m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k) (hmn' : m + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ) {X : Finset (Tor (ellT G.T.L G.T.mT))}
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c) (b : LBond G.T) (hkb : kb m G.n b ∈ X) :
    {p // p ∈ sigX hmn X b} ≃ {p' // p' ∈ sigX hmn' (X.image G.cellMap) (G.lbMap b (G.init_mem hXX b hkb))} := by
  have hb := G.init_mem hXX b hkb
  have hkb' : kb (S := G.T') m G.n (G.lbMap b hb) = G.cellMap (kb m G.n b) :=
    G.kb_lbMap hmn' hv (G.dvd_N0 hmn) (G.dvd_N0' hmn') b hb (G.crd_mem hXL hXX hkb)
  have hinj := G.cellMap_injOn hXL hXX
  have hmem0 : ∀ p : {p // p ∈ sigX hmn X b}, G.cellMap p.1.1 ∈ sig0 hmn' (G.lbMap b hb) := fun p => by
    have hpX : p.1.1 ∈ X := (Finset.mem_filter.1 p.2).2
    have hp0 := p.1.2
    unfold sig0 at hp0 ⊢
    rw [Finset.mem_erase] at hp0 ⊢
    refine ⟨fun h => hp0.1 (hinj hpX hkb (h.trans hkb')), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact G.cellMap_lat hv (G.dvd_N0 hmn) (G.dvd_N0' hmn') (hXL _ hpX) (G.crd_mem hXL hXX hpX)
  refine Equiv.ofBijective (fun p => ⟨⟨G.cellMap p.1.1, hmem0 p⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_filter.1 p.2).2⟩⟩) ⟨fun p q h => ?_, fun p' => ?_⟩
  · have h1 : G.cellMap p.1.1 = G.cellMap q.1.1 := congrArg (fun r => r.1.1) h
    exact Subtype.ext (Subtype.ext (hinj (Finset.mem_filter.1 p.2).2 (Finset.mem_filter.1 q.2).2 h1))
  · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (Finset.mem_filter.1 p'.2).2
    have hc0 : c ∈ sig0 hmn b := by
      unfold sig0
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      refine ⟨fun h => ?_, hXL c hc⟩
      have h0 := p'.1.2
      unfold sig0 at h0
      rw [Finset.mem_erase] at h0
      exact h0.1 (by rw [← hce, h, hkb'])
    exact ⟨⟨⟨c, hc0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩, Subtype.ext (Subtype.ext hce)⟩

end WGrid

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
lemma cellEquiv_apply {m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k) (hmn' : m + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ) {X : Finset (Tor (ellT G.T.L G.T.mT))}
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c) (b : LBond G.T) (hkb : kb m G.n b ∈ X)
    (p : {p // p ∈ sigX hmn X b}) : (G.cellEquiv hmn hmn' hv hXL hXX b hkb p).1.1 = G.cellMap p.1.1 := rfl

omit [NeZero N] in
/-- `Y(σ)` grows with `σ`. -/
lemma Ysig_mono {S : SeqDom} {m n : ℕ} {hmn : m + n ≤ S.mT + S.k} {b : LBond S} {σ A : Finset (Pb hmn b)}
    (h : σ ⊆ A) : Ysig hmn b σ ⊆ Ysig hmn b A := by
  rintro y (hy | hy)
  · exact Or.inl hy
  · obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
    exact Or.inr (Set.mem_iUnion₂.2 ⟨c, h hc, hyc⟩)

omit [NeZero N] in
/-- `Y(σ(X, b))` lies in the union of the cells of `X`. -/
lemma Ysig_sigX_sub {S : SeqDom} {m n : ℕ} {hmn : m + n ≤ S.mT + S.k} {X : Finset (Tor (ellT S.L S.mT))}
    (b : LBond S) (hkb : kb m n b ∈ X) :
    Ysig hmn b (sigX hmn X b) ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c := by
  rintro y (hy | hy)
  · exact Set.mem_iUnion₂.2 ⟨_, hkb, hy⟩
  · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨_, (Finset.mem_filter.1 hp).2, hyp⟩

omit [NeZero N] in
/-- The union of the cells of the image polymer. -/
lemma iUnion_image {m : ℕ} {X : Finset (Tor (ellT G.T.L G.T.mT))} :
    (⋃ c' ∈ X.image G.cellMap, cell (piSide (S := G.T') m G.n) c') =
      ⋃ c ∈ X, cell (piSide (S := G.T') m G.n) (G.cellMap c) := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · rintro ⟨c', ⟨c, hc, rfl⟩, hy⟩
    exact ⟨c, hc, hy⟩
  · rintro ⟨c, hc, hy⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hy⟩

/-- **The terms at corresponding bonds agree**, at quadruples admissible on sets `W`, `W'` which contain `X(ω)` for
every walk with `X⁺(ω)` in the cells of `X`, respectively of `τ(X)`. -/
theorem term_lbMapW {Gg : GaugeGroup N} (hG : Gg.LieInput) {RW m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k)
    (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m) (hn : G.T.Ω (G.n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m) (hn' : G.T'.Ω (G.n + 1) = ∅)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {I I' : Type}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T')
    (hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (b : LBond G.T) (hkb : kb m G.n b ∈ X)
    {W : Set (Site (SequenceAverages.N0 G.T))}
    (hW : ∀ ω₁ : RWalk G.hD RW, Xplus G.n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c → ω₁.X ⊆ W)
    {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : ∀ ω₁ : RWalk G.hD' RW, Xplus G.n ω₁ ⊆ ⋃ c' ∈ X.image G.cellMap, cell (piSide (S := G.T') m G.n) c' →
      ω₁.X ⊆ W')
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 W Φ)
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' W' Φ')
    (hE : Φ'.EqOn (G.τ.transportQuad G.X Φ) (G.τ.map '' G.X)) :
    term (Finset.univ : Finset (Pb hmn' (G.lbMap b (G.init_mem hXX b hkb)))).toList
        (sigX hmn' (X.image G.cellMap) (G.lbMap b (G.init_mem hXX b hkb)))
        (fbS hG hmn' ω' K' (G.lbMap b (G.init_mem hXX b hkb))
          (sigX hmn' (X.image G.cellMap) (G.lbMap b (G.init_mem hXX b hkb))) Φ') 0 =
      term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0 := by
  have hb := G.init_mem hXX b hkb
  have hkb' : kb (S := G.T') m G.n (G.lbMap b hb) = G.cellMap (kb m G.n b) :=
    G.kb_lbMap hmn' hv (G.dvd_N0 hmn) (G.dvd_N0' hmn') b hb (G.crd_mem hXL hXX hkb)
  have hR : 1 < min (Real.exp (δ * (G.T.L : ℝ) ^ m / 2 ^ 14 / 2)) (Real.exp (δ' * (G.T'.L : ℝ) ^ m / 2 ^ 14 / 2)) :=
    lt_min (one_lt_poly_radius hδ) (one_lt_poly_radius hδ')
  have hf := fbS_analytic_polyW hmn hG h4L hMw hn hRM hK hδ b (sigX hmn X b) (Ysig_sigX_sub b hkb) hW hΦ
  have hf' := fbS_analytic_polyW hmn' hG h4L' hMw' hn' hRM' hK' hδ' (G.lbMap b hb)
    (sigX hmn' (X.image G.cellMap) (G.lbMap b hb))
    (Ysig_sigX_sub (G.lbMap b hb) (by rw [hkb']; exact Finset.mem_image_of_mem _ hkb)) hW' hΦ'
  refine term_eq_of_corners _ (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) _
    (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) hR _
    (fun p hp => hf p fun i => (hp i).trans (min_le_left _ _)) _
    (fun p hp => hf' p fun i => (hp i).trans (min_le_right _ _)) _ _ (G.cellEquiv hmn hmn' hv hXL hXX b hkb)
    fun σ => ?_
  have hsub : σ.map (Function.Embedding.subtype _) ⊆ sigX hmn X b := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  have hsub' : (σ.map (G.cellEquiv hmn hmn' hv hXL hXX b hkb).toEmbedding).map (Function.Embedding.subtype _) ⊆
      sigX hmn' (X.image G.cellMap) (G.lbMap b hb) := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.2
  rw [fbS_corner hmn' hG ω' K' (G.lbMap b hb) hsub' Φ', fbS_corner hmn hG ω K b hsub Φ]
  refine G.lb_cornerW hG hmn hmn' hv h4L hMw hn hsep hRM h4L' hMw' hn' hsep' hRM' hK hK' hδ hδ' hloc X hXL hXX hN hN'
    hsm b hkb hb _ (fun p hp => (Finset.mem_filter.1 (hsub hp)).2) _ ?_ hW
    (fun ω₁ h => hW' ω₁ (by rw [G.iUnion_image]; exact h)) hΦ hΦ' hE
  ext x
  constructor
  · intro hx
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hq
    exact ⟨r.1.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨r.1, Finset.mem_map.2 ⟨r, hr, rfl⟩, rfl⟩), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hc)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨(G.cellEquiv hmn hmn' hv hXL hXX b hkb r).1,
      Finset.mem_map.2 ⟨G.cellEquiv hmn hmn' hv hXL hXX b hkb r, Finset.mem_map.2 ⟨r, hr, rfl⟩, rfl⟩, rfl⟩)


/-- **The terms at corresponding bonds agree.** -/
theorem term_lbMap {Gg : GaugeGroup N} (hG : Gg.LieInput) {RW m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k)
    (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m) (hn : G.T.Ω (G.n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m) (hn' : G.T'.Ω (G.n + 1) = ∅)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {I I' : Type}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T')
    (hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (b : LBond G.T) (hkb : kb m G.n b ∈ X)
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 G.X Φ)
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' (G.τ.map '' G.X) Φ')
    (hE : Φ'.EqOn (G.τ.transportQuad G.X Φ) (G.τ.map '' G.X)) :
    term (Finset.univ : Finset (Pb hmn' (G.lbMap b (G.init_mem hXX b hkb)))).toList
        (sigX hmn' (X.image G.cellMap) (G.lbMap b (G.init_mem hXX b hkb)))
        (fbS hG hmn' ω' K' (G.lbMap b (G.init_mem hXX b hkb))
          (sigX hmn' (X.image G.cellMap) (G.lbMap b (G.init_mem hXX b hkb))) Φ') 0 =
      term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0 := by
  have hIm := G.image_cells X hXL hXX hN hN'
  refine G.term_lbMapW hG hmn hmn' hv h4L hMw hn hsep hRM h4L' hMw' hn' hsep' hRM' hK hK' hδ hδ' hloc X hXL hXX hN hN'
    hsm b hkb (fun ω₁ h => ?_) (fun ω₁ h => ?_) hΦ hΦ' hE
  · have h1 := X_sub_Yminus (S := G.T) h
    rwa [Yminus_eq, ← hXX] at h1
  · have h1 := X_sub_Yminus (S := G.T') h
    rwa [Yminus_eq, G.iUnion_image, ← hIm] at h1
end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`cor:determinant-locality`**, at quadruples admissible on sets `W`, `W'` which contain `X(ω)` for every walk
with `X⁺(ω)` in the cells of `X`, respectively of `τ(X)` (such as the core's `X⁻`): for a polymer `X` of `π_{n+1}` whose
fine sites form the set of the grid map, sets
of bonds of the layer `n` which the grid map carries onto each other at the bonds with both ends in `X`, and the log
families of the two settings with the conclusion of `lem:walk-locality`, the term `E'^d(τX)` at a quadruple which agrees
on `τ(X)` with the transport of `Φ` equals `E^d(X)` at `Φ`. -/
theorem determinant_localityW {Gg : GaugeGroup N} (hG : Gg.LieInput) (hO : G.InRegion) {RW m : ℕ}
    (hmn : m + G.n ≤ G.T.mT + G.T.k)
    (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m) (hn : G.T.Ω (G.n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m) (hn' : G.T'.Ω (G.n + 1) = ∅)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {I I' : Type}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T')
    (hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (Sset : Finset (LBond G.T)) (Sset' : Finset (LBond G.T')) (hSn : ∀ b ∈ Sset, b.1.1 = G.n)
    (hSn' : ∀ b ∈ Sset', b.1.1 = G.n)
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), WGrid.bondEnd G.T c ∈ G.X →
      (G.lbMap c hc ∈ Sset' ↔ c ∈ Sset))
    {W : Set (Site (SequenceAverages.N0 G.T))}
    (hW : ∀ ω₁ : RWalk G.hD RW, Xplus G.n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c → ω₁.X ⊆ W)
    {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : ∀ ω₁ : RWalk G.hD' RW, Xplus G.n ω₁ ⊆ ⋃ c' ∈ X.image G.cellMap, cell (piSide (S := G.T') m G.n) c' →
      ω₁.X ⊆ W')
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 W Φ)
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' W' Φ')
    (hE : Φ'.EqOn (G.τ.transportQuad G.X Φ) (G.τ.map '' G.X)) :
    Ed hG hmn' ω' K' Sset' (X.image G.cellMap) Φ' = Ed hG hmn ω K Sset X Φ := by
  have hIm := G.image_cells X hXL hXX hN hN'
  unfold Ed
  congr 1
  -- the bonds whose second end leaves `X` contribute nothing
  have hz : ∀ b ∈ Sset.filter (fun b => kb m G.n b ∈ X),
      term (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) (fbS hG hmn ω K b (sigX hmn X b) Φ) 0 ≠ 0 →
        WGrid.bondEnd G.T b ∈ G.X := by
    intro b hb hne
    by_contra hend
    apply hne
    have hkb := (Finset.mem_filter.1 hb).2
    refine term_eq_zero_of_corners _ (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
      (one_lt_poly_radius hδ) _ (fbS_analytic_polyW hmn hG h4L hMw hn hRM hK hδ b _ (Ysig_sigX_sub b hkb) hW hΦ) _
      fun σ hσ => ?_
    rw [fbS_corner hmn hG ω K b hσ Φ]
    refine lb_zero_of_endW hmn hG hRM hK b (hSn b (Finset.mem_filter.1 hb).1) σ
      ((Ysig_mono hσ).trans (Ysig_sigX_sub b hkb)) hW hΦ fun h => hend ?_
    rw [hXX]
    exact h
  have hz' : ∀ b' ∈ Sset'.filter (fun b' => kb m G.n b' ∈ X.image G.cellMap),
      term (Finset.univ : Finset (Pb hmn' b')).toList (sigX hmn' (X.image G.cellMap) b')
        (fbS hG hmn' ω' K' b' (sigX hmn' (X.image G.cellMap) b') Φ') 0 ≠ 0 →
        WGrid.bondEnd G.T' b' ∈ G.τ.map '' G.X := by
    intro b' hb' hne
    by_contra hend
    apply hne
    have hkb' := (Finset.mem_filter.1 hb').2
    refine term_eq_zero_of_corners _ (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))
      (one_lt_poly_radius hδ') _ (fbS_analytic_polyW hmn' hG h4L' hMw' hn' hRM' hK' hδ' b' _ (Ysig_sigX_sub b' hkb')
        hW' hΦ') _ fun σ hσ => ?_
    rw [fbS_corner hmn' hG ω' K' b' hσ Φ']
    refine lb_zero_of_endW hmn' hG hRM' hK' b' (hSn' b' (Finset.mem_filter.1 hb').1) σ
      ((Ysig_mono hσ).trans (Ysig_sigX_sub b' hkb')) hW' hΦ' fun h => hend ?_
    rw [hIm, ← G.iUnion_image]
    exact h
  rw [← Finset.sum_filter_of_ne hz, ← Finset.sum_filter_of_ne hz']
  symm
  refine Finset.sum_bij (fun b hb => G.lbMap b (G.init_mem hXX b (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2))
    (fun b hb => ?_) (fun b₁ h₁ b₂ h₂ he => G.lbMap_inj _ _ he) (fun b' hb' => ?_) (fun b hb => ?_)
  · -- the image bond
    obtain ⟨hb1, hend⟩ := Finset.mem_filter.1 hb
    obtain ⟨hbS, hkb⟩ := Finset.mem_filter.1 hb1
    have hb0 := G.init_mem hXX b hkb
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hS b hb0 hend).2 hbS, ?_⟩, ?_⟩
    · rw [G.kb_lbMap hmn' hv (G.dvd_N0 hmn) (G.dvd_N0' hmn') b hb0 (G.crd_mem hXL hXX hkb)]
      exact Finset.mem_image_of_mem _ hkb
    · rw [G.bondEnd_lbMap hO b hb0 hend]
      exact ⟨_, hend, rfl⟩
  · -- every bond of the second sum is an image
    obtain ⟨hb1, hend'⟩ := Finset.mem_filter.1 hb'
    obtain ⟨hbS', hkb'⟩ := Finset.mem_filter.1 hb1
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hkb'
    have hinit : initialFine G.T' b' ∈ G.τ.map '' G.X := by
      rw [hIm]
      refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
      rw [hce]
      exact (kb_spec (S := G.T') m G.n b').2
    obtain ⟨x, hx, hxe⟩ := hinit
    obtain ⟨b, hb0, rfl⟩ := G.lbMap_surj b' hx hxe.symm
    have hkbc : kb m G.n b = c := by
      have h1 : G.T'.ef (G.τ.map (initialFine G.T b)) ∈ cell (piSide (S := G.T) m G.n) (G.cellMap c) := by
        have h2 := (kb_spec (S := G.T') m G.n (G.lbMap b hb0)).2
        rw [← hce] at h2
        have h3 : piSide (S := G.T') m G.n = piSide (S := G.T) m G.n := by
          rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
          show ((G.S'.L ^ (m + G.n) : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (m + G.n) : ℕ) : ℝ) * eta G.S.L G.S.k
          rw [G.hL, G.hk]
        rw [h3] at h2
        rw [← G.initialFine_lbMap b hb0]
        exact h2
      have h4 := (G.mem_cell_map (hXL c hc) (G.crd_mem hXL hXX hc) hb0 _).1 h1
      exact cell_unique hmn (kb_spec (S := G.T) m G.n b).1 (hXL c hc) (kb_spec (S := G.T) m G.n b).2 h4
    have hend : WGrid.bondEnd G.T b ∈ G.X := by
      obtain ⟨y, hy, hye⟩ := hend'
      rw [G.bondEnd_of_map hO b hb0 hy hye.symm]
      exact hy
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hS b hb0 hend).1 hbS', hkbc ▸ hc⟩, hend⟩, rfl⟩
  · -- the terms
    have hkb := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2
    exact (G.term_lbMapW hG hmn hmn' hv h4L hMw hn hsep hRM h4L' hMw' hn' hsep' hRM' hK hK' hδ hδ' hloc X hXL hXX
      hN hN' hsm b hkb hW hW' hΦ hΦ' hE).symm


/-- **`cor:determinant-locality`**: for a polymer `X` of `π_{n+1}` whose fine sites form the set of the grid map, sets
of bonds of the layer `n` which the grid map carries onto each other at the bonds with both ends in `X`, and the log
families of the two settings with the conclusion of `lem:walk-locality`, the term `E'^d(τX)` at a quadruple which agrees
on `τ(X)` with the transport of `Φ` equals `E^d(X)` at `Φ`. -/
theorem determinant_locality {Gg : GaugeGroup N} (hG : Gg.LieInput) (hO : G.InRegion) {RW m : ℕ}
    (hmn : m + G.n ≤ G.T.mT + G.T.k)
    (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m) (hn : G.T.Ω (G.n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m) (hn' : G.T'.Ω (G.n + 1) = ∅)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {I I' : Type}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T')
    (hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (Sset : Finset (LBond G.T)) (Sset' : Finset (LBond G.T')) (hSn : ∀ b ∈ Sset, b.1.1 = G.n)
    (hSn' : ∀ b ∈ Sset', b.1.1 = G.n)
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), WGrid.bondEnd G.T c ∈ G.X →
      (G.lbMap c hc ∈ Sset' ↔ c ∈ Sset))
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 G.X Φ)
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' (G.τ.map '' G.X) Φ')
    (hE : Φ'.EqOn (G.τ.transportQuad G.X Φ) (G.τ.map '' G.X)) :
    Ed hG hmn' ω' K' Sset' (X.image G.cellMap) Φ' = Ed hG hmn ω K Sset X Φ := by
  have hIm := G.image_cells X hXL hXX hN hN'
  refine G.determinant_localityW hG hO hmn hmn' hv h4L hMw hn hsep hRM h4L' hMw' hn' hsep' hRM' hK hK' hδ hδ' hloc X
    hXL hXX hN hN' hsm Sset Sset' hSn hSn' hS (fun ω₁ h => ?_) (fun ω₁ h => ?_) hΦ hΦ' hE
  · have h1 := X_sub_Yminus (S := G.T) h
    rwa [Yminus_eq, ← hXX] at h1
  · have h1 := X_sub_Yminus (S := G.T') h
    rwa [Yminus_eq, G.iUnion_image, ← hIm] at h1
end WGrid

end GridMaps
end CoreLean
