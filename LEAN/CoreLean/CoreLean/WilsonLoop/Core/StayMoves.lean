module

public import CoreLean.WilsonLoop.Core.LocalisedLandau
public import CoreLean.WilsonLoop.Core.MinimalSequenceBridge
public import CoreLean.WilsonLoop.Core.WalkMoveForm
public import CoreLean.WilsonLoop.Core.UncutWalks
public import CoreLean.LAPairBgTerm

/-!
# The quadruples of the configurations `U_ι`

Core, `lem:component-weight`, proof, "The configurations `U_ι`" and "The quadruples along the move", and proof of (iv), the move (1).  Let `F` be a gauge field
which is regular with the constant `α` and in the axial gauge on the support `N = Y(ι)^∼` of a walk, and let `U_ι(F)` be the minimal configuration of
`def:component-weight`(iii), (v) for the averages of `F`.  On the set `X(ω(ι))` the quadruple `(U_ι(F), 0, 0, J(U_ι(F)))` is admissible, and a chain of moves
of the cost `C α` leads to it from the quadruple of `F`: the move along the form `A` of `eq:minimiser-of-averages`, and the gauge transformation `w`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity WalkFamilies RetainedUnit RetainedSmallField PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WalkFamilies

/-- Quadruples which agree on `X` have transforms which agree on `X`. -/
theorem Quad.EqOn.gauge {S : SeqDom} {Φ Ψ : Quad S N} {X : Set (Site (SequenceAverages.N0 S))} (h : Φ.EqOn Ψ X)
    (u : Site (SequenceAverages.N0 S) → GLN) : (Φ.gauge u).EqOn (Ψ.gauge u) X :=
  ⟨fun x hx => congrArg (Ad (u x)) (h.1 x hx),
    fun μ x hx hx' => ⟨congrArg (fun g => u x * g * (u (x + unit _ μ))⁻¹) (h.2.1 μ x hx hx').1, congrArg (Ad (u x)) (h.2.1 μ x hx hx').2⟩,
    fun μ ν x h1 h2 h3 h4 => congrArg (Ad (u x)) (h.2.2 μ ν x h1 h2 h3 h4)⟩

/-- **The ends of a chain of moves** may be replaced by quadruples which agree with them on `X`. -/
theorem WalkMove.congr [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
    {RW : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔)
    {X : Set (Site (SequenceAverages.N0 S))} {Φ Φ' : Quad S N} {ε : ℝ} (h : WalkMove hD RW hG 𝔔 X Φ Φ' ε) :
    ∀ {Ψ Ψ' : Quad S N}, Ψ.EqOn Φ X → Ψ'.EqOn Φ' X → WalkMove hD RW hG 𝔔 X Ψ Ψ' ε := by
  induction h with
  | move U w hT hw hadm h0 h1 => exact fun e e' => .move U w hT hw hadm (GridMaps.Quad.EqOn.trans' e h0) (GridMaps.Quad.EqOn.trans' e' h1)
  | gauge u hΦ hu hΦu hρ h1 =>
    exact fun e e' => .gauge u (GridMaps.admissible_of_eqOn hloc (Quad.EqOn.symm e) hΦ) hu
      (GridMaps.admissible_of_eqOn hloc ((Quad.EqOn.symm e).gauge u) hΦu) hρ (GridMaps.Quad.EqOn.trans' e' (GridMaps.Quad.EqOn.trans' h1 ((Quad.EqOn.symm e).gauge u)))
  | symm _ ih => exact fun e e' => .symm (ih e' e)
  | trans _ _ ih ih' => exact fun e e' => .trans (ih e (.refl _ X)) (ih' (.refl _ X) e')

end WalkFamilies

namespace WilsonLoop

open DomainSeq RetainedVariational

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The quadruple of `U_ι(F)`** (see the module documentation).  `Y` is the union of the cubes of `π_n` which meet the set `X` of the walk, and `N` is
`Y^∼`; `C₀ α` is the bound of the form `A` and of `w - 1`. -/
theorem exists_stayMove [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ → eMc + 5 ≤ e →
    let T := D.toSeqDom
    10 * T.L ^ T.mM < T.L ^ T.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq T n).mM), (20 + 2 * RW) * T.L * T.L ^ mw ≤ T.L ^ T.mM → 6 * T.L * (21 * T.L) * T.L ^ m₁ ≤ T.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq T n) mw) (hM : 12 ≤ (walkSeq T n mw hmw hC).L ^ (walkSeq T n mw hmw hC).mM)
      (hR : 12 * (walkSeq T n mw hmw hC).L ≤ (walkSeq T n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq T n mw hmw hC).L (walkSeq T n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq T n mw hmw hC) hM hR ΩD) [Fact (T.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
    IsLocalDomains G (QGamXT (S := walkSeq T n mw hmw hC) (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) →
    ∀ (hg : e + n ≤ S.mT + S.k) {Y W : Finset (Site S.size)}, (S.grid (e + n) hg).IsUnion Y → (S.grid (e + n) hg).IsUnion W →
      RetainedSmallField.fineSet T (tilde T (gridSide T (T.L ^ T.mM) n) (S.toTorus Y)) = Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) →
      (∀ y ∈ Y, ∀ z ∉ W, S.L ^ (e + n) ≤ dinf y z) → W ⊆ D.Ω n →
    ∀ {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₀ → SupportField.restrict W F ∈ regularFields D W P.hG α →
      (∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
      ((2 * RW + 20) * T.L * (T.L : ℝ) ^ mw + 2 * (T.L : ℝ) ^ m₁) * ((T.L : ℝ) ^ 3 * α) ≤ c5' →
      2 * (T.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * T.L * (T.L : ℝ) ^ mw + 2 * (T.L : ℝ) ^ m₁) * ((T.L : ℝ) ^ 3 * α) ≤ cGam' / 2 →
      64 * (T.L : ℝ) ^ 6 * α ≤ γ → α ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (cGam' / (8 * (T.L : ℝ) ^ 4)) (γ / (64 * (T.L : ℝ) ^ 6 * (1 + 2560 * N)))) → C₀ * α < c →
    ∀ X ⊆ Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)),
    let F₀ : Config N (SequenceAverages.N0 T) := F.toConfig.cast D.size_eq_N0
    let V : Config N (SequenceAverages.N0 T) :=
      ((D.transportedMinimiser P W n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).toConfig.cast D.size_eq_N0
    ∃ w : Site (SequenceAverages.N0 T) → GLN, (∀ x, w x ∈ G.carrier) ∧ (∀ x, ‖((w x : GLN) : Mat) - 1‖ ≤ C₀ * α) ∧
      WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        (⟨V, 0, 0, current (PairConcrete.aC T) hG V⟩ : Quad (walkSeq T n mw hmw hC) N) ∧
      WalkMove (S := walkSeq T n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨F₀, 0, 0, current (PairConcrete.aC T) hG F₀⟩ ⟨V, 0, 0, current (PairConcrete.aC T) hG V⟩ (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, HW⟩ := exists_walkMove_form (N := N) G hG G.isClosed_mats G.isConnected_carrier (SeqDom.torus L hLo (by omega)) hL28
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := exists_localised_landau hr hG L K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, HL⟩ := HK eMc heMc
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ heMe T hmT mw RW hmw hsz h126 hC hM hR ΩD hD _ ccube cE cGam cGam' γ β RX hc0 hc1 hc2 hc3
    hc48 hγ hβ hβ1 hloc hg Y W hY hW hYW hdist hWΩ F α hα hαc hFr hFax n1 n2 n3 n4 c hc hCc X hXY F₀ V
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right S.L_pos h
  obtain ⟨A, w, hA, hw, hw1, hAw⟩ := HL hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ
    (fun hg' => hW.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hWΩ hα hαc hFr hFax
  refine ⟨w, hw, hw1, ?_⟩
  set F₁ : Config N (SequenceAverages.N0 T) := ((SupportField.restrict W F).extend 1).toConfig.cast D.size_eq_N0 with hF₁
  -- the set on which the bounds hold
  set t : ℕ := (2 * S.L ^ (eMc + 2) + 2) * S.L ^ (n + 1) with ht
  have htL : t + 2 ≤ S.L ^ (e + n) := by
    have h1 : 2 * S.L ^ (eMc + 2) + 2 ≤ S.L ^ (eMc + 3) := by
      have h2 : 3 * S.L ^ (eMc + 2) ≤ S.L ^ (eMc + 3) := by rw [pow_succ S.L (eMc + 2), mul_comm]; exact Nat.mul_le_mul_left _ h3L
      have h4 : S.L ^ 1 ≤ S.L ^ (eMc + 2) := hple (by omega)
      rw [pow_one] at h4
      omega
    have h2 : t ≤ S.L ^ (eMc + n + 4) := (Nat.mul_le_mul_right _ h1).trans_eq (by rw [← pow_add]; congr 1; omega)
    have h3 : 3 * S.L ^ (eMc + n + 4) ≤ S.L ^ (eMc + n + 5) := by rw [pow_succ S.L (eMc + n + 4), mul_comm]; exact Nat.mul_le_mul_left _ h3L
    have h4 : 1 ≤ S.L ^ (eMc + n + 4) := pow_pos S.L_pos _
    have h5 : S.L ^ (eMc + n + 5) ≤ S.L ^ (e + n) := hple (by omega)
    omega
  let Z : Set (Site (SequenceAverages.N0 T)) := Site.cast D.size_eq_N0 '' {x : Site S.size | ∀ z ∉ W, t ≤ dinf x z}
  have hZW : Z ⊆ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    by_contra h
    have h1 := hx x h
    rw [dinf_self] at h1
    have h2 : 0 < t := Nat.mul_pos (by omega) (pow_pos S.L_pos _)
    omega
  have hYf : RetainedSmallField.fineSet T (S.toTorus Y) = Site.cast D.size_eq_N0 '' (Y : Set (Site S.size)) := D.ef_preimage_toTorus Y
  -- the sites within two steps of `Y`
  have hY2 : ∀ y ∈ Y, ∀ x : Site S.size, dinf y x ≤ 2 → x.cast D.size_eq_N0 ∈ Z := fun y hy x hx => ⟨x, fun z hz => by
    have h1 := hdist y hy z hz
    have h2 := dinf_triangle y x z
    omega, rfl⟩
  have hunit : ∀ (x : Site S.size) (μ : Fin 4), dinf x (x + unit _ μ) ≤ 1 ∧ dinf x (x - unit _ μ) ≤ 1 := fun x μ => by
    have h1 : ∀ y : Site S.size, dinf y (y + unit _ μ) ≤ 1 := fun y => by simpa only [one_smul] using RetainedSmallField.dinf_add_nsmul_unit_le y 1 μ
    refine ⟨h1 x, ?_⟩
    have h2 := h1 (x - unit _ μ)
    rwa [sub_add_cancel, dinf_comm] at h2
  have hXi : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond T Z μ x := fun μ x' hx' hx'' => by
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
  -- the field and the form on this set
  have hBd : RetainedBaseFieldBounds (S := T) hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) F₁ α := by
    have h1 := ((supportedRegularField_toSupported_iff (D := D) P.hG α _ hα.le).2 hFr).2
    rwa [SupportField.supportedConfigValue_toSupported] at h1
  have hWn : ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), x ∈ T.toDomSeq.Ω n := by
    rintro _ ⟨x, hx, rfl⟩
    refine T.mem_toDomSeq_Ω.2 ?_
    rw [D.ef_eq_emb, Site.cast_symm_cast]
    exact D.emb_mem_toSeqDom_Ω.2 (hWΩ hx)
  have hF₁G : ∀ μ x, F₁ μ x ∈ G.carrier := by
    rw [hF₁, ← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  have hAZ : ∀ x ∈ Z, ∀ μ, sp T.L T.k n * ‖A μ x‖ ≤ C₀ * α ∧ (∀ ν, sp T.L T.k n ^ 2 * ‖Dfw (PairConcrete.aC T) F₁ ν (A μ) x‖ ≤ C₀ * α) ∧
      sp T.L T.k n ^ 3 * ‖Ds2 (PairConcrete.aC T) F₁ (D1 (PairConcrete.aC T) F₁ A) μ x‖ ≤ C₀ * α ∧
      V μ x = (AverageHolo.moveC F₁ (PairConcrete.aC T • A)).gauge w μ x := fun x hx μ => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hAw μ y hy
  have hsn : 0 < sp T.L T.k n := Lattices.sp_pos T.Lpos n
  have hΩT : T.Ω (n + 2) = ∅ := by
    show S.toTorus (D.Ω (n + 2)) = ∅
    rw [hΩ, Scales.toTorus_empty]
  have HW' := HW T n hSL (Nat.lt_of_succ_le hn) hΩT hmT mw RW hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1
    (S.toTorus Y) (by rw [D.gridSide_toSeqDom]; exact (D.isCubeUnion_toTorus_iff hg).2 hY) (by rw [hYW]; exact hWn) Set.univ
    (isWalkSupport_univ _ _ _ _ _)
  simp only [latSupport_univ, Set.inter_univ] at HW'
  obtain ⟨hadm, hmove⟩ := HW' Z
    (by rintro y hy; obtain ⟨x, hx, rfl⟩ := hYf.subset hy.1; exact hY2 x hx x (by rw [dinf_self]; omega)) (by rw [hYW]; exact hZW) F₁ A α (C₀ * α) hα.le (mul_pos hC₀ hα) hF₁G
    (fun μ x => G.lie_subset_lieC (hA μ x))
    (fun μ ν x _ hx => by
      rw [hYW] at hx
      exact (hBd n hnk).1 μ ν x ⟨⟨hx.1, hWn _ hx.1⟩, ⟨hx.2.1, hWn _ hx.2.1⟩, ⟨hx.2.2.1, hWn _ hx.2.2.1⟩, ⟨hx.2.2.2, hWn _ hx.2.2.2⟩⟩)
    (fun μ x hx => by
      rw [hYW] at hx
      have h1 := (hBd n hnk).2 μ x ⟨hx.1.1, hWn _ hx.1.1⟩ ⟨hx.1.2, hWn _ hx.1.2⟩ fun ν hν =>
        ⟨⟨(hx.2 ν hν).1.1, (hx.2 ν hν).1.2.2.1, (hx.2 ν hν).1.2.1, by rw [add_right_comm]; exact (hx.2 ν hν).1.2.2.2⟩,
          ⟨(hx.2 ν hν).2.1, (hx.2 ν hν).2.2.2.1, (hx.2 ν hν).2.2.1, by rw [add_right_comm]; exact (hx.2 ν hν).2.2.2.2⟩⟩
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1)
    (fun x hx μ => (hAZ x hx μ).1) (fun x hx μ ν => (hAZ x hx μ).2.1 ν) (fun μ x hx => (hAZ x hx.1.1 μ).2.2.1) n1 n2 n3 n4 c hc hCc hloc X
    (by rw [hYf]; exact hXY) hXi
  have hag : ∀ ν y, y ∈ Z → y + unit _ ν ∈ Z → V ν y = (AverageHolo.moveC F₁ (PairConcrete.aC T • A)).gauge w ν y := fun ν y hy _ => (hAZ y hy ν).2.2.2
  obtain ⟨h1, h2⟩ := WalkMove.gauge_of_admissible (V' := V) hcx hloc hw hadm hmove (fun x _ => hw1 x) fun μ x hx hx' =>
    ⟨hag μ x (hXi μ x hx hx').1.1 (hXi μ x hx hx').1.2, current_eq_of_interior T hG hag (hXi μ x hx hx')⟩
  -- the field `F` and its restriction to `N` agree there
  have hFF : ∀ ν y, y ∈ Z → y + unit _ ν ∈ Z → F₀ ν y = F₁ ν y := fun ν y hy hy' => by
    obtain ⟨x, hx, rfl⟩ := hZW hy
    rw [← Site.cast_add_unit] at hy'
    obtain ⟨x', hx', he⟩ := hZW hy'
    obtain rfl := Site.cast_injective _ he
    rw [hF₁]
    show Config.cast _ _ _ _ = Config.cast _ _ _ _
    rw [Config.cast_apply_cast, Config.cast_apply_cast]
    exact (congrArg (fun g : G.carrier => (g : GLN)) (SupportField.extend_of_mem 1 (SupportField.restrict W F) (μ := ν) (x := x) (mem_bondsIn.2 ⟨hx, hx'⟩))).symm
  exact ⟨h1, h2.congr hloc ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨hFF μ x (hXi μ x hx hx').1.1 (hXi μ x hx hx').1.2,
    current_eq_of_interior T hG hFF (hXi μ x hx hx')⟩, fun _ _ _ _ _ _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩⟩

end MinimiserConstants

end WilsonLoop

end CoreLean

end
