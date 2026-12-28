module

public import CoreLean.WilsonLoop.Core.PairMoves
public import CoreLean.WilsonLoop.Core.ComplexStepTransport
public import CoreLean.WilsonLoop.Core.LocalisedMovedGauge

/-!
# The uncut walks at a complex pair

Core, `lem:component-weight`(iv), proof, "The three moves" and "The kernels of the uncut walks", for a pair `(e^{ia₀A'}U, D^*K + Dψ + p)` whose base `U` is regular
and in the axial gauge on the supports `Y(ι)^∼` of the walks which stay in the neighbourhood of a component. The configuration `U_ι(e^{ia₀A'}U)` is
`(e^{ia₀ℋ_ι}U_ι(U))^{w_ι}`, and the chain of the three moves leads from the quadruple of the pair to that of `e^{ia₀ℋ_ι}U_ι(U)`: back to the quadruple of `U`, to that of
`U_ι(U)`, and along `ℋ_ι`. The matrices are `u_ι(x) = τ_x(e^{ia₀A'}U)⁻¹w_ι(x)`. The configuration reads `A'` on the bonds of the support only (`movedField_cutAd`), so
that the form is cut off to them.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The form `a₀A'` of a pair, on the lattice on which the averages are formed. -/
def DomainSeq.pairForm {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (A' : Form1 N (SequenceAverages.N0 D.toSeqDom)) :
    Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun μ z => PairConcrete.aC D.toSeqDom • A' μ ((z.cast S.size_eq_nn.symm).cast D.size_eq_N0)

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The size of the form of a pair**, cut off to a set in `Ω_n`: with `Ω_{n+2} = ∅` the units there are at least `a_n`. -/
theorem DomainSeq.norm_cutAd_pairForm_lt {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hΩ : D.Ω (n + 2) = ∅)
    {W : Finset (Site S.size)} (h1 : W ⊆ D.Ω n) {n' : ℝ} (hn' : 0 < n') (F₀ : Config N (SequenceAverages.N0 D.toSeqDom)) (A' : Form1 N (SequenceAverages.N0 D.toSeqDom))
    (b1 : ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) F₀ A' q x‖ ≤ n') :
    ‖cutAd W (1 : Site S.size → G.carrier) (D.pairForm A')‖ < 2 * n' * ((S.L : ℝ) ^ n)⁻¹ := by
  have hηp : 0 < eta S.L S.k := eta_pos S.L_pos
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.L_pos) n
  refine lt_of_le_of_lt (b := n' * ((S.L : ℝ) ^ n)⁻¹) ?_ (mul_lt_mul_of_pos_right (by linarith only [hn']) (inv_pos.2 hLn))
  have h0 : 0 ≤ n' * ((S.L : ℝ) ^ n)⁻¹ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun μ => (pi_norm_le_iff_of_nonneg h0).2 fun z => ?_
  obtain ⟨x, rfl⟩ := Site.cast_surjective S.size_eq_nn z
  by_cases hx : x ∈ W ∧ x + unit _ μ ∈ W
  swap
  · refine le_of_eq_of_le ?_ h0
    change ‖cutAd W (1 : Site S.size → G.carrier) (D.pairForm A') μ (x.cast S.size_eq_nn)‖ = 0
    rw [cutAd, Site.cast_symm_cast, ite_eq_right hx, norm_zero]
  · change ‖cutAd W (1 : Site S.size → G.carrier) (D.pairForm A') μ (x.cast S.size_eq_nn)‖ ≤ _
    rw [cutAd_apply hx.1 hx.2, GaugeGroup.opNorm_Ad ((1 : Site S.size → G.carrier) x).2, DomainSeq.pairForm, Site.cast_symm_cast, norm_smul]
    have h4 := b1 _ ⟨x, hx.1, rfl⟩
    have h5 : ‖A' μ (x.cast D.size_eq_N0)‖ ≤ ‖fun μ => A' μ (x.cast D.size_eq_N0)‖ := norm_le_pi_norm (fun μ => A' μ (x.cast D.size_eq_N0)) μ
    have hxΩ : x.cast D.size_eq_N0 ∈ D.toSeqDom.toDomSeq.Ω n := by
      refine D.toSeqDom.mem_toDomSeq_Ω.2 ?_
      rw [D.ef_eq_emb, Site.cast_symm_cast]
      exact D.emb_mem_toSeqDom_Ω.2 (h1 hx.1)
    have hΩT : D.toSeqDom.Ω (n + 2) = ∅ := by
      show S.toTorus (D.Ω (n + 2)) = ∅
      rw [hΩ, Scales.toTorus_empty]
    have h6 := (spacing_mem_of_mem D.toSeqDom hΩT hxΩ).1
    have h7 : sp S.L S.k n * ‖A' μ (x.cast D.size_eq_N0)‖ ≤ n' := by
      refine (mul_le_mul h6 h5 (norm_nonneg _) (vectorBlockSpacing_pos _ _).le).trans (le_trans ?_ h4)
      exact le_add_of_nonneg_right (by positivity)
    have h8 : ‖PairConcrete.aC D.toSeqDom‖ = eta S.L S.k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos D.toSeqDom).le]
      rfl
    rw [h8, ← div_eq_mul_inv, le_div_iff₀ hLn]
    refine le_of_eq_of_le ?_ h7
    rw [sp]; ring

/-- **The walks are uncut at a pair whose base is in the axial gauge** (see the module documentation). The costs of the three moves are those of `exists_pairMove`,
`exists_stayMove`, and `exists_movedMove`. -/
theorem MinimiserConstants.exists_isUncut_pair [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ C₁ C₂ C₃ c₁ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 1 ≤ C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < c₁ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ → eMc + 6 ≤ e →
      10 * D.toSeqDom.L ^ D.toSeqDom.mM < D.toSeqDom.L ^ D.toSeqDom.mT →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD), (20 + 2 * f.RW) * S.L * S.L ^ mw ≤ S.L ^ (e - 1) → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < f.cGam' → f.cGam' ≤ f.cGam → f.cGam ≤ f.cE → f.cE ≤ f.ccube → f.ccube ≤ 1 / 48 → 0 < γ → 0 < f.β → ∀ βd : ℝ, f.β ≤ βd → βd < 1 →
    ∀ (hg : e + n ≤ S.mT + S.k) {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₀ →
      ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * (C₁ * α)) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * (C₁ * α)) ≤ f.cGam' / 2 →
      64 * (S.L : ℝ) ^ 6 * (C₁ * α) ≤ γ → C₁ * α ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (f.cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → C₀ * α < c →
    ∀ c' : ℝ, c' = min f.cGam' γ / (64 * (S.L : ℝ) ^ 3) →
    ∀ (Sb : Set (Bd D.toSeqDom n)) {κc : Type*} (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))),
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    let F₀ : Config N (SequenceAverages.N0 D.toSeqDom) := F.toConfig.cast D.size_eq_N0
    ∃ (𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
      (w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN),
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) ∧
      ∀ (A' : Form1 N (SequenceAverages.N0 D.toSeqDom)) (K' : Form2 N (SequenceAverages.N0 D.toSeqDom)) (ψ : Form0 N (SequenceAverages.N0 D.toSeqDom))
        (p : Form1 N (SequenceAverages.N0 D.toSeqDom)) (n' γ₀ : ℝ), 0 < n' → 0 ≤ γ₀ →
        (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ ν x, K' μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) → (∀ μ ν x, K' ν μ x = -K' μ ν x) →
        (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
          (∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
            vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) F₀ A' q x‖ ≤ n') ∧
          LocalSizeAt (S := D.toSeqDom) (S.toTorus W) F₀ βd γ₀ K' ψ p) →
        2 * S.L * n' ≤ c₀ → C₂ * (2 * S.L * n') < c → (S.L : ℝ) ^ 3 * α + n' + γ₀ < c' →
      let V : Config N (SequenceAverages.N0 D.toSeqDom) := AverageHolo.moveC F₀ (PairConcrete.aC D.toSeqDom • A')
      let Φ : Quad (walkSeq D.toSeqDom n mw hmw hC) N := ⟨V, K', ψ, pairRemainder D.toSeqDom Set.univ F₀ V K' ψ p⟩
      let Z : A.outerI Sb → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun ι => cutAd (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) (D.pairForm A')
      let U : A.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun ι =>
        AverageHolo.moveC (D.walkField P hn hg F (A.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z ι))
      let Ψ : A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun ι => ⟨U ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U ι)⟩
      let u : A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun ι x =>
        (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) x
      ∀ Y, A.IsUncut Sb Yc Y Φ Ψ u
        (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n')))) (C₃ * (2 * S.L * n')) := by
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨cs, Bs, ms, hcs, hBs, Hs⟩ := MinimiserConstants.exists_stayMove (N := N) hr hG L hL28 hLo
  obtain ⟨cm, Bm, mm, hcm, hBm, Hm⟩ := MinimiserConstants.exists_movedMove (N := N) hr hG L hL28 hLo
  obtain ⟨cp, Bp, mp, hcp, hBp, Hp⟩ := exists_pairMove (N := N) hG L hL28 hLo
  obtain ⟨ct, Kt, hct, hKt, Ht⟩ := exists_cStepTransport_moved (N := N) hG hcx hr L
  refine ⟨min cs (min cm cp), max Bs (max Bm Bp), max ms (max mm mp), lt_min hcs (lt_min hcm hcp), hBs.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨es, HKs⟩ := Hs K hK
  obtain ⟨em, HKm⟩ := Hm K hK
  refine ⟨max es em, fun eMc heMc => ?_⟩
  obtain ⟨c₀s, C₀s, hc₀s, hC₀s, HLs⟩ := HKs eMc ((le_max_left _ _).trans heMc)
  obtain ⟨c₀m, C₀m, C₁m, hc₀m, hC₀m, hC₁m, HLm⟩ := HKm eMc ((le_max_right _ _).trans heMc)
  refine ⟨min (min c₀s c₀m) (min ct (1 / (32 * (Kt + C₀m)))), C₀s, max 1 C₁m, C₀m, 8 * (Kt + C₀m), c₀m,
    lt_min (lt_min hc₀s hc₀m) (lt_min hct (by positivity)), hC₀s, le_max_left _ _, hC₀m, by positivity, hc₀m, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ heMe hmT rM f mw hmw hC γ CD ΩD _ A hsz h126 hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg F α hα hαc
    n1 n2 n3 n4 c hc hCc c' hc' Sb κc Yc hY F₀
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  have h3L := S.three_le_L
  have hβ1 := hββ.trans_lt hβd
  -- the numbers of the three moves
  have hM : ∀ {m : ℕ}, m ≤ max ms (max mm mp) → 6 * S.L * (21 * S.L) * S.L ^ m ≤ S.L ^ mw := fun h =>
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos h)).trans h126
  have hαC : α ≤ max 1 C₁m * α := le_mul_of_one_le_left hα.le (le_max_left _ _)
  have hαC₁ : C₁m * α ≤ max 1 C₁m * α := mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le
  have hn1 : ∀ {m : ℕ} {β' c5 : ℝ}, m ≤ max ms (max mm mp) → 0 ≤ β' → β' ≤ max 1 C₁m * α → min cs (min cm cp) ≤ c5 →
      ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m) * ((S.L : ℝ) ^ 3 * β') ≤ c5 := fun hm hβ0 hβ' hc5 => by
    refine (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hβ' (by positivity)) (by positivity) (by positivity)).trans (n1.trans hc5)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hm) zero_le_two)
  have hn2 : ∀ {m : ℕ} {β' B : ℝ}, m ≤ max ms (max mm mp) → 0 ≤ β' → β' ≤ max 1 C₁m * α → 0 ≤ B → B ≤ max Bs (max Bm Bp) →
      2 * (S.L : ℝ) ^ 2 * B * ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m) * ((S.L : ℝ) ^ 3 * β') ≤ f.cGam' / 2 := fun hm hβ0 hβ' hB0 hB => by
    have hB1 := hB0.trans hB
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) ?_ (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left hβ' (by positivity))
      (by positivity) (by positivity)).trans n2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hm) zero_le_two)
  have hms : ms ≤ max ms (max mm mp) := le_max_left _ _
  have hmm : mm ≤ max ms (max mm mp) := (le_max_left _ _).trans (le_max_right _ _)
  have hmp : mp ≤ max ms (max mm mp) := (le_max_right _ _).trans (le_max_right _ _)
  have h64 : ∀ {β' : ℝ}, β' ≤ max 1 C₁m * α → 64 * (S.L : ℝ) ^ 6 * β' ≤ γ := fun h => (mul_le_mul_of_nonneg_left h (by positivity)).trans n3
  -- the supports of the walks
  have hdist : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), ∀ y ∈ (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀), ∀ z ∉ D.walkSupport hg X₀,
      S.L ^ (e + n) ≤ dinf y z := fun X₀ y hy z hz => by
    have h6 := (S.grid (e + n) hg).distGE_unionSites (r := 1) (X := D.meetingCubes hg X₀) (Y := (Cubes.enlarge (D.meetingCubes hg X₀))ᶜ)
      (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) y hy z
      (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => hz (mem_unionSites.2 h7)))
    rw [one_mul] at h6
    exact h6.trans (Nat.sub_le _ _)
  have hXY : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), X₀ ⊆ Site.cast D.size_eq_N0 '' ((S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀) : Set (Site S.size)) :=
    fun X₀ x' hx' => by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    exact ⟨x, mem_unionSites.2 (by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx', rfl⟩), rfl⟩
  -- the forms and the transformations
  have hex : ∀ ι, ∃ (𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
      (w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN), ∀ X, (A.outerω Sb ι).X ⊆ Yc X →
      IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₀m C₀m 𝒜 w ∧
      ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c₀m → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ → C₀m * t < c →
        let V₁ := D.walkField P hn hg F (A.outerω Sb ι).X
        let V₂ : Config N (SequenceAverages.N0 D.toSeqDom) := AverageHolo.moveC V₁ (PairConcrete.aC D.toSeqDom • 𝒜 Z)
        WalkFamilies.Admissible A.hD f.RW (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X
          (⟨V₂, 0, 0, current (PairConcrete.aC D.toSeqDom) hG V₂⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N) ∧
        WalkMove A.hD f.RW hG (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X
          ⟨V₁, 0, 0, current (PairConcrete.aC D.toSeqDom) hG V₁⟩ ⟨V₂, 0, 0, current (PairConcrete.aC D.toSeqDom) hG V₂⟩ (2 / (c / (C₀m * t))) := fun ι => by
    by_cases hι : ∃ X, (A.outerω Sb ι).X ⊆ Yc X
    swap
    · exact ⟨0, 1, fun X hX => absurd ⟨X, hX⟩ hι⟩
    obtain ⟨X₁, hX₁⟩ := hι
    obtain ⟨h1, h2, h3⟩ := hY ι X₁ hX₁
    obtain ⟨𝒜, w, h4, h5⟩ := HLm hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ heMe hg (isUnion_unionSites _) (isUnion_unionSites _) (hdist (A.outerω Sb ι).X) h1 hα
      (hαc.trans ((min_le_left _ _).trans (min_le_right _ _))) h2 h3
    exact ⟨𝒜, w, fun X _ => ⟨h4, fun Z hZ t ht htc hZn hCt => h5 hmT mw f.RW hmw hsz (hM hmm) hC A.hM A.hR A.hD f.ccube f.cE f.cGam f.cGam' γ f.β f.RX hc0 hc1 hc2 hc3 hc48
      hγ hβ hβ1 A.loc (hn1 hmm (by positivity) hαC₁ ((min_le_right _ _).trans (min_le_left _ _)))
      (hn2 hmm (by positivity) hαC₁ hBm ((le_max_left _ _).trans (le_max_right _ _))) (h64 hαC₁) (hαC₁.trans n4) c hc Z hZ t ht htc hZn hCt _ (hXY _)⟩⟩
  choose 𝒜 w hAw using hex
  refine ⟨𝒜, w, fun ι X hX => (hAw ι X hX).1, ?_⟩
  intro A' K' ψ p n' γ₀ hn' hγ₀ hA' hK' hψ hp hKa hb hn'c hn'C hlt V Φ Z U Ψ u Y ι X _ hX
  obtain ⟨h1, h2, h3⟩ := hY ι X hX
  obtain ⟨b1, b2⟩ := hb ι X hX
  set X₀ := (A.outerω Sb ι).X with hX₀
  set W := D.walkSupport hg X₀ with hWd
  have ht0 : 0 < 2 * S.L * n' := by positivity
  -- the form on the support
  have hsn : 0 < sp S.L S.k n := Lattices.sp_pos S.L_pos n
  have hηp : 0 < eta S.L S.k := eta_pos S.L_pos
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos hL0 n
  have hZl : ∀ ρ z, Z ι ρ z ∈ G.lieC := cutAd_mem_lieC hG W _ fun μ z => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA' μ _)
  have hZn : ‖Z ι‖ < 2 * n' * ((S.L : ℝ) ^ n)⁻¹ := D.norm_cutAd_pairForm_lt hΩ h1 hn' F₀ A' b1
  have hZn' : ‖Z ι‖ < 2 * S.L * n' * ((S.L : ℝ) ^ (n + 1))⁻¹ := hZn.trans_eq (by rw [pow_succ]; field_simp)
  have htm : 2 * S.L * n' ≤ c₀m := hn'c.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the three moves
  obtain ⟨g1, g2⟩ := (hAw ι X hX).2 (Z ι) hZl _ ht0 htm hZn' hn'C
  obtain ⟨_, _, _, _, k2⟩ := HLs hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ (by omega) hmT mw f.RW hmw A.size (hM hms) hC A.hM A.hR A.hD f.ccube f.cE f.cGam f.cGam'
    γ f.β f.RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 A.loc hg (Y := (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀)) (W := W) (isUnion_unionSites _) (isUnion_unionSites _)
    (by rw [D.gridSide_toSeqDom]; exact D.fineSet_tilde_toTorus hg _) (hdist X₀) h1 hα (hαc.trans ((min_le_left _ _).trans (min_le_left _ _))) h2 h3
    (hn1 hms hα.le hαC (min_le_left _ _)) (hn2 hms hα.le hαC hBs (le_max_left _ _)) (h64 hαC) (hαC.trans n4) c hc hCc X₀ (hXY X₀)
  obtain ⟨-, k3⟩ := Hp hSL D hn hΩ (by omega) hg (Y := (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀)) (W := W) (isUnion_unionSites _) (hdist X₀) h1 hα h2 hmT
    mw f.RW hmw hsz (hM hmp) hC A.hM A.hR A.hD f.ccube f.cE f.cGam f.cGam' γ f.β βd f.RX hc0 hc1 hc2 hc3 hc48 hγ hβ hββ hβd A.loc
    (hn1 hmp hα.le hαC ((min_le_right _ _).trans (min_le_right _ _))) (hn2 hmp hα.le hαC hBp ((le_max_right _ _).trans (le_max_right _ _))) c' hc' A' K' ψ p n' γ₀ hn'.le hγ₀
    hA' hK' hψ hp hKa b1 b2 hlt X₀ (hXY X₀)
  refine ⟨g1, (k3.symm.trans k2).trans g2, fun x hx => ?_⟩
  -- the matrices
  obtain ⟨x, hxY, rfl⟩ := hXY X₀ hx
  have hxW : ∀ y, dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ W := fun y hy => by
    by_contra h
    have h4 := hdist X₀ x hxY y h
    have h5 : 3 * S.L ^ (n + 1) ≤ S.L ^ (n + 2) := by rw [pow_succ S.L (n + 1), mul_comm]; exact Nat.mul_le_mul_left _ h3L
    have h6 : S.L ^ (n + 2) ≤ S.L ^ (e + n) := Nat.pow_le_pow_right S.L_pos (by omega)
    have h7 : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
    omega
  have hP : ∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := fun y ν σ h => by
    have h4 := plaqDev_extend_le_of_mem_regularFields D P.hG hα.le h2 F hnk (Finset.subset_inter h (h.trans h1))
    rwa [SupportField.extend_restrict] at h4
  have h2n : 2 * n' ≤ 2 * S.L * n' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le_two hL1) hn'.le
  obtain ⟨-, d2, -⟩ := Ht hSL (by omega) D P hPr hPt hn hα.le (hαc.trans ((min_le_right _ _).trans (min_le_left _ _))) hP x hxW
    (fun hxΩ => h3 x (hxW x (by rw [dinf_self]; exact Nat.zero_le _)) n ((D.toDomSeq.mem_iff x (n + 1)).1 hxΩ)) (Z ι) hZl (2 * n') (by positivity)
    (h2n.trans (hn'c.trans ((min_le_right _ _).trans (min_le_left _ _)))) hZn
  obtain ⟨-, -, -, -, d5, -⟩ := (hAw ι X hX).1.moved (Z ι) hZl _ ht0 htm hZn'
  have hsum : Kt * (2 * S.L * n') + C₀m * (2 * S.L * n') ≤ 1 / 16 := by
    have h4 := hn'c.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h4
    linarith only [h4]
  intro M
  have h4 := norm_Ad_inv_mul_sub_le (d2.trans (mul_le_mul_of_nonneg_left h2n hKt.le)) (d5 (x.cast D.size_eq_N0)) hsum M
  rw [← add_mul, ← mul_assoc] at h4
  change ‖Ad ((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) (x.cast D.size_eq_N0)) M - M‖ ≤ _ ∧
    ‖Ad ((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ * w ι (Z ι) (x.cast D.size_eq_N0))⁻¹ M - M‖ ≤ _
  rw [Site.cast_symm_cast]
  exact h4

end WilsonLoop

end CoreLean

end
