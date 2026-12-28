module

public import CoreLean.WilsonLoop.Core.StepUncutTerms
public import CoreLean.WilsonLoop.Core.StepSmallTerms

@[expose] public section

/-!
# The terms of the weights in `P(X)` for small `γ`

Core (`BALABAN_CORE.tex`), `lem:component-weight`(iv), (v), and the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the terms `ℜ(X)` and `𝔚(X)` of a family of steps are
parts of the new boundary term with the bound `β e^{-(23/20)κd(X)}` for an arbitrary `β > 0`, if the number `c_h` of the boundary fields, the radii of the arguments, and `γ` are small in this order.

* `exists_seqConst`: a number which depends only on `L` and `M` of a sequence has a bound with this property.
* `HistoryTests.BoundaryChangeStep.linSize_pi`: the linear size of a set of cubes on the lattice of the step.
* `exists_gamma_uncutTerms`: **the two terms.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

/-- **A number which depends only on `L` and `M` of a sequence** is bounded by a constant for all the sequences with the given `L` and `M`. -/
theorem exists_seqConst (L m : ℕ) (f : SeqDom → ℝ) (hf : ∀ T T' : SeqDom, T.L = T'.L → T.mM = T'.mM → f T = f T') : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : SeqDom, T.L = L → T.mM = m → f T ≤ K := by
  by_cases h : ∃ T : SeqDom, T.L = L ∧ T.mM = m
  · obtain ⟨T₀, h1, h2⟩ := h
    exact ⟨|f T₀|, abs_nonneg _, fun T k1 k2 => (hf T T₀ (k1.trans h1.symm) (k2.trans h2.symm)).trans_le (le_abs_self _)⟩
  · exact ⟨0, le_rfl, fun T k1 k2 => (h ⟨T, k1, k2⟩).elim⟩

/-- The linear size of a set of cubes of `π_{n+1}` on the lattice of the step. -/
theorem HistoryTests.BoundaryChangeStep.linSize_pi {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n}
    {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (hj : n + 1 ≤ S.seqDom.k) {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X) :
    (stepGrid S.seqDom hj).linSize X = (C.pi (n + 1) hk).linSize X :=
  (linSize_stepGrid hj hX).trans ((WalkFamilies.linearSize_gset (S := S.seqDom) hk X).trans (S.linSize_eq_d hX).symm)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DD" => (ℓ.step σ (S ω₀).hLR).toDomainSeq
set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => walkSeq (S ω₀).seqDom n mw hmw hC
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sb" => (S ω₀).innerSet Λ

/-- **The terms of the weights `ℜ`, `𝔚` hold for `γ`**: at admissible numbers for `γ` there is one choice of the forms and of the transformations of the uncut walks for which both terms are parts with
the bound `βe^{-(23/20)κd}`, for all domains `X`, and are holomorphic in the outer field. -/
def UncutTermsHold.{u, v} {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) (eMc : ℕ) (C₂ c₁ : ℝ)
    (D : ThresholdData) (F : ActNums) (e mw : ℕ) (γF CD κ K₂ Cr cR β ch c₂ γ : ℝ) (hγ : 0 < γ) : Prop :=
  ∀ {s : StepNumbers} {C : CubeSystem},
      s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → ∀ (_ : C.L = L) (_ : C.eM = e)
      {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Ωs : Type u} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
      (Pb : BoundaryNumbers G C.toScales C.eM 27),
      Pb.r = r → Pb.eMc = eMc → Pb.𝔱 = TransportRule.mean C.toScales Pb.hr Pb.hG → Pb.M₁ = K.M₁ → Pb.a₀v = K.a₀v → Pb.a₁v = K.a₁v → K.eM₁ ≤ C.mT + C.k → 10 * C.L ^ C.eM < C.L ^ C.mT →
    ∀ {rM : ℝ} {hj : n + 1 ≤ (S ω₀).seqDom.k} {hmw : mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) mw}
      [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep hG rM F hj hmw hC (S ω₀).seqDom.collarDomain γF CD) {βd : ℝ}, F.β ≤ βd → βd < 1 →
    -- the numbers of the arguments
    ∀ {α t n' γ₀ E : ℝ}, 0 < α → t ≤ α → 0 ≤ t → 0 ≤ n' → 0 ≤ γ₀ → E = s.ϑ n / s.g n → (1 + E ^ 2) * (α + n' + γ₀) ≤ c₂ →
    -- the regions, the components, and the sets
    ∀ {Λ : Finset (C.r (n + 1) hk).Idx}, Λ ⊆ Cubes.shrink 1 (σ.region : Finset _) → Sb ⊆ bStarO (S ω₀).seqDom n → ∀ {m q : ℕ}, q + 2 ≤ C.M * C.R (n + 1) * C.L →
      q + 1 ≤ m * (C.M * C.L) → Real.exp (-(F.δI / 16 * q)) ≤ Cr * Real.exp (-(cR * C.R (n + 1))) → Real.exp (-(F.δI / 16 * (-1))) ≤ Cr →
    -- the backgrounds
    ∀ (hg' : C.eM + n ≤ C.mT + C.k) {Fg : Ωs → GField G C.size}, (∀ ω ι X', (A.outerω Sb ι).X ⊆ (S ω₀).compRegion (hmw := hmw) (hC := hC) m X' → (DD).walkSupport hg' (A.outerω Sb ι).X ⊆ (DD).Ω n ∧
        SupportField.restrict ((DD).walkSupport hg' (A.outerω Sb ι).X) (Fg ω) ∈ regularFields DD ((DD).walkSupport hg' (A.outerω Sb ι).X) Pb.hG α ∧
          ∀ x ∈ (DD).walkSupport hg' (A.outerω Sb ι).X, ∀ l < (DD).toDomSeq.sc x, Pb.𝔱.chainStep Pb.hr (Fg ω) l x = 1) →
    let Z : A.outerI Sb → Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ := fun ι =>
      cutAd ((DD).walkSupport hg' (A.outerω Sb ι).X) (1 : Site C.size → G.carrier) ((DD).pairForm 0)
    ∃ (𝒜 : Ωs → A.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 (DD).toSeqDom))
      (w : Ωs → A.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 (DD).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ ω ι X', (A.outerω Sb ι).X ⊆ (S ω₀).compRegion (hmw := hmw) (hC := hC) m X' →
        IsMovedMinimiser DD Pb ((DD).walkSupport hg' (A.outerω Sb ι).X) n hj (Fg ω) c₁ C₂ (𝒜 ω ι) (w ω ι)) ∧
      -- the sets, for this choice of the forms and of the transformations
      ∀ {P : Type v} {θ g φ₁ ϑ R : ℝ} {δ : Fin (n + 1) → ℝ} {free : Prop} {pa : Ωs → P} {Y W : Finset (Site (SequenceAverages.N0 TT))}
      {Yt Ys Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} {Bo Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 TT))} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 TT))}
      {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 TT) → P → Set (RepArgs N (SequenceAverages.N0 TT) (n + 1))} {An : Finset (Site (SequenceAverages.N0 TT))}
      {Fl : Ωs → ScaleForms N (SequenceAverages.N0 TT)} {U : Ωs → Config N (SequenceAverages.N0 TT)} {h : Ωs → Fin (n + 1) → Form1 N (SequenceAverages.N0 TT)}
      {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG} {rr : ℝ} {X : Finset (C.pi (n + 1) hk).Idx}, IsConn X →
      (S ω₀).TermSets A Λ rr m hg' X Y W Ysh Yt Ys (Bo (Fin.last n)) (Rb (Fin.last n)) → StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ (K₂ * E) (Fin.last n) Nb 𝒟 Fl pa U h →
      StepAdm Yt Ys βd t n' γ₀ A Ysh R (n + 1) → 1 ≤ R → δ (Fin.last n) = 2 * s.bdFieldRadius C.k ch (n + 1) → δ (Fin.last n) ≤ 1 / 32 → 0 ≤ δ (Fin.last n) → g = s.g n → (∀ ω, (S ω).g = g) →
      ϑ = (H.ϑ n).toReal → (∀ ω, (S ω).OuterArgs Λ hmw hC (Fin.last n) (Fl ω) (h ω) (A' ω)) → 0 ≤ θ → θ ≤ 1 → (∀ ω, U ω = (Fg ω).toConfig.cast (DD).size_eq_N0) →
      let UU : Ωs → A.outerI Sb → Config N (SequenceAverages.N0 (DD).toSeqDom) := fun ω ι =>
        AverageHolo.moveC ((DD).walkField Pb hj hg' (Fg ω) (A.outerω Sb ι).X) (PairConcrete.aC (DD).toSeqDom • 𝒜 ω ι (Z ι))
      let Ψ : Ωs → A.outerI Sb → Quad TT N := fun ω ι => ⟨UU ω ι, 0, 0, _root_.CoreLean.current (PairConcrete.aC (DD).toSeqDom) hG (UU ω ι)⟩
      let u : Ωs → A.outerI Sb → Site (SequenceAverages.N0 (DD).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun ω ι x =>
        ((DD).cStepTransport n hj (AverageHolo.moveC ((Fg ω).cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast (DD).size_eq_N0.symm))⁻¹ * w ω ι (Z ι) x
      HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ (K₂ * E) (Fin.last n) Nb 𝒬 𝒟) Fl pa
          (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
          (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (fun Y' => A.cutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y'
              ⟨U ω, 0, 0, _root_.CoreLean.current (aC TT) hG (U ω)⟩ (outerDataAt S ω₀ A A' ω) +
            A.uncutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC TT) hG (U ω)⟩ (Ψ ω) (u ω) (outerDataAt S ω₀ A A' ω)) X)
          (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))) ∧
        HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ (K₂ * E) (Fin.last n) Nb 𝒬 𝒟) Fl pa
          (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
          (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (fun Y' => A.changePot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' (Ψ ω) (u ω) (outerVarAt S ω₀ A A' ω)
            (outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω)) X)
          (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))) ∧
        ∀ ω, ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = X →
          IsWeightHolo S ω₀ A Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) (U ω) (Ψ ω) (u ω) Y'

/-- **The terms `ℜ(X)` and `𝔚(X)` of a family of steps for small `γ`.** With `E = ϑ_n/g_n` the outer field is at most `K₂E`, and `β` is any positive number. -/
theorem exists_gamma_uncutTerms {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    (hL49 : 49 ≤ L) (hLo : Odd L) :
    ∃ m₁ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ C₂ c₁ : ℝ, 0 < C₂ ∧ 0 < c₁ ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.q₁ = D.q₀ → ∀ {F : ActNums} {e mw : ℕ} {γF CD κ K₂ Cr cR β : ℝ},
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γF → 0 < F.β → 0 ≤ F.γr → 32 * L ≤ F.RX + 9 → (20 + 2 * F.RW) * L * L ^ mw ≤ L ^ (e - 1) →
      6 * L * (21 * L) * L ^ m₁ ≤ L ^ mw → eMc + 6 ≤ e → 5 * (kappaC + 1) ≤ κ → 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F.δI * (L : ℝ) ^ e → 0 < K₂ → 0 ≤ Cr → 0 < cR → 0 < β →
    ∃ ch₀ c₂ : ℝ, 0 < ch₀ ∧ 0 < c₂ ∧ ∀ {ch : ℝ}, 0 < ch → ch ≤ ch₀ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → UncutTermsHold hG K eMc C₂ c₁ D F e mw γF CD κ K₂ Cr cR β ch c₂ γ hγ := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H₁⟩ := exists_uncutTerms (N := N) hr hG L (by omega) hLo
  refine ⟨m₁, fun K hK => ?_⟩
  obtain ⟨eMc₀, H₂⟩ := H₁ K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, HL⟩ := H₂ eMc heMc
  refine ⟨C₂, c₁, hC₂, hc₁, ?_⟩
  intro D hp₀ hq₁ F e mw γF CD κ K₂ Cr cR β f1 f2 f3 f4 f5 hγF hβF hγr hRX hsz h126 heM hκ hκM hK₂ hCr hcR hβ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  obtain ⟨c, hc⟩ : ∃ c, c = min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (L : ℝ) ^ 4)) (γF / (64 * (L : ℝ) ^ 6 * (1 + 2560 * N)))) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = min F.cGam' γF / (64 * (L : ℝ) ^ 3) := ⟨_, rfl⟩
  have hcp : 0 < c := by rw [hc]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcp' : 0 < c' := by rw [hc']; exact div_pos (lt_min f1 hγF) (by positivity)
  -- the constants of the walks
  obtain ⟨Kcut, hKcut0, hKcut⟩ := exists_seqConst L mw (fun T => cutCst F T ((L : ℝ) ^ e) CD (4 / 5 * κ)) fun T T' h1 h2 => cutCst_congr h1 h2 ..
  obtain ⟨Kunc, hKunc0, hKunc⟩ := exists_seqConst L mw (fun T => uncutCst L c c' C₀ C₂ C₃ (2 ^ 9 * (8 * ((L : ℝ) ^ e) ^ 4) * (countND F.RW * F.outerC T CD) * (8 * T.toContSeq.c1 (1 / 2) (F.δI / 8)) *
    Real.exp (45 * (4 / 5 * κ + 1)))) fun T T' h1 _ => by simp only [outerC_congr h1, c1_eq h1]
  have hKs := activitySumConst_nonneg κ L
  obtain ⟨Ks, hKse⟩ : ∃ Ks, Ks = activitySumConst κ L := ⟨_, rfl⟩
  rw [← hKse] at hKs
  obtain ⟨s₀, hs₀, HR⟩ := exists_radii_nums (L := L) (W := (2 * F.RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m₁) (W' := 0) (c5' := 1) (B2' := 0) (cG := F.cGam') (γ := γF)
    (b₁ := 1 / (48 * Real.sqrt N)) hL1 (by positivity) le_rfl hc₀ hC₀.le (zero_le_one.trans hC₁) hC₂.le hC₃.le hcp hcp' hc5 one_pos hB2 le_rfl f1 hγF (by positivity)
  obtain ⟨ch₀, τ, hch₀, -, hτ, HN⟩ := exists_gamma_smallTerms D hp₀ hq₁ (K₂ := K₂) (Kt := 0) (Kc := Ks * Kcut) (Ku := Ks * Kunc) (Kj := 0) (Cr := Cr) (cR := cR) (cJ := 1) (β := β) hK₂ le_rfl
    (mul_nonneg hKs hKcut0) (mul_nonneg hKs hKunc0) le_rfl hCr hcR one_pos hβ
  refine ⟨ch₀, min s₀ τ / 4, hch₀, div_pos (lt_min hs₀ hτ) (by norm_num), fun {ch} hch hchc => ?_⟩
  obtain ⟨γ₁, g1, g1', H₃⟩ := HN hch hchc
  refine ⟨γ₁, g1, g1', ?_⟩
  intro γ hγ hγ5 s C hs hCL heC H n hk eM₁ R₂ ℓ σ Ωs S ω₀ Pb p1 p2 p3 p4 p5 p6 heM₁ h10 rM hj hmw hC _ A βd hβd hβ1 α t n' γ₀ E hα htα ht0 hn0 hγ0 hE hx Λ hΛ1 hSb m q hq1 hq2 hl₂ he₁ hg' Fg hFg Z
  obtain ⟨tO, htO⟩ : ∃ tO, tO = (2 * K₂ + 40 * (D.A₁ / D.A₀) + 1) * E := ⟨_, rfl⟩
  -- the radii
  obtain ⟨x, hxe⟩ : ∃ x, x = α + (n' + α) + (γ₀ + α) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxe]; positivity
  have hx4 : (1 + E ^ 2) * x ≤ min s₀ τ := by
    have h1 : x ≤ 4 * (α + n' + γ₀) := by rw [hxe]; linarith only [hα, hn0, hγ0]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + E ^ 2)
    linarith only [h2, hx]
  obtain ⟨r1, r2, -⟩ := HR (α := α) (n' := n' + α) (γ₀ := γ₀ + α) (R := 0) hα.le (by positivity) (by positivity) le_rfl (by
    rw [← hxe, add_zero, one_mul]
    exact ((le_mul_of_one_le_left hx0 (by linarith only [sq_nonneg E])).trans hx4).trans (min_le_left _ _))
  subst hCL heC
  obtain ⟨𝒜, w, hmv, HV⟩ := HL S ω₀ Pb rfl p1 p2 p3 p4 p5 p6 heM₁ heM h10 A hsz h126 f1 f2 f3 f4 f5 hγF hβF hγr hRX hβd hβ1 hα htα ht0 hn0 hγ0 hα hc hc' r1 r2 hΛ1 hSb hq1 hq2 hg' hFg
  refine ⟨𝒜, w, hmv, ?_⟩
  intro P θ g φ₁ ϑ R δ free pa Y W Yt Ys Ysh Bo Rb Nb 𝒬 𝒟 An Fl U h A' rr X hX hTS hb hAd hR hδe hδ hδ0 hge hgS hϑ hA hθ hθ1 hU
  have hg0 : 0 < g := by rw [hge]; exact (hs.ĝ_pos n hk.le).trans_le (hs.ĝ_le_g n hk.le)
  obtain ⟨-, ⟨hϱ1, htO0, htO'⟩, H₄⟩ := H₃ γ hγ hγ5 hs hk hE hδe rfl htO
  have hE0 : 0 < E := pos_of_mul_pos_right (htO ▸ htO0) (by have := D.A₀_pos; have := D.A₁_pos; positivity)
  obtain ⟨-, s2, s3⟩ := H₄ (l₁ := 0) (x := x) (by positivity) hl₂ he₁ hx0 (hx4.trans (min_le_right _ _))
  have hk5 := HV (κ := 4 / 5 * κ)
    (ϱ := E ^ 2 / ch) (tO := tO) (free := free) (𝒬 := 𝒬) (An := An) hTS hb hAd hR hδ hδ0 hg0 hgS hϑ hA (by positivity) hθ (by linarith only [hκ, kappaC_pos]) hκM hϱ1 htO0.le
    (by rw [hge]; exact htO' hθ hθ1) hU
  obtain ⟨B, hB⟩ : ∃ B, B = uncutCst C.L c c' C₀ C₂ C₃ (2 ^ 9 * (8 * ((C.L : ℝ) ^ C.eM) ^ 4) * (countND F.RW * F.outerC (walkSeq (S ω₀).seqDom n mw hmw hC) CD) *
    (8 * (walkSeq (S ω₀).seqDom n mw hmw hC).toContSeq.c1 (1 / 2) (F.δI / 8)) * Real.exp (45 * (4 / 5 * κ + 1))) := ⟨_, rfl⟩
  have hBK : B ≤ Kunc := by rw [hB]; exact hKunc (walkSeq (S ω₀).seqDom n mw hmw hC) rfl rfl
  have hB0 : 0 ≤ B := by rw [hB]; unfold uncutCst; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = cutCst F (walkSeq (S ω₀).seqDom n mw hmw hC) (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) CD (4 / 5 * κ) := ⟨_, rfl⟩
  have hVK : V ≤ Kcut := by rw [hV]; exact hKcut (walkSeq (S ω₀).seqDom n mw hmw hC) rfl rfl
  have ha0 : 0 ≤ B * x * tO ^ 2 := by positivity
  have k5 := A.sum_uncut_le hL49 hκ (X := X) hX (q := q) (t := tO) ha0
  have k6 := A.sum_change_le hL49 hκ (X := X) hX (q := q) (t := tO) ha0 (one_pos.trans hϱ1)
  rw [(S ω₀).linSize_pi hj hX] at k5 k6
  rw [← hV] at k5 k6
  obtain ⟨l₂, hl₂e⟩ : ∃ l, l = Real.exp (-(F.δI / 16 * q)) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁e⟩ : ∃ l, l = Real.exp (-(F.δI / 16 * (-1))) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l₂ := by rw [hl₂e]; exact (Real.exp_pos _).le
  have he0 : 0 ≤ e₁ := by rw [he₁e]; exact (Real.exp_pos _).le
  rw [← hl₂e] at k5 k6 s2 s3
  rw [← he₁e] at k6 s3
  have hKs' : (S ω₀).seqDom.L = C.L := rfl
  rw [hKs', ← hKse] at k5 k6
  have q1 : Ks * (V * l₂ * tO ^ 2) ≤ Ks * Kcut * l₂ * tO ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVK hl0) (sq_nonneg tO)) hKs
    exact h1.trans (le_of_eq (by ring))
  have q2 : Ks * (V * e₁ * tO ^ 2) ≤ Ks * Kcut * e₁ * tO ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVK he0) (sq_nonneg tO)) hKs
    exact h1.trans (le_of_eq (by ring))
  have q3 : Ks * (B * x * tO ^ 2) ≤ Ks * Kunc * x * tO ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hx0) (sq_nonneg tO)) hKs
    exact h1.trans (le_of_eq (by ring))
  have t5 : Ks * (V * l₂ * tO ^ 2 + B * x * tO ^ 2) ≤ β := by linarith only [q1, q3, s2]
  have t6 : Ks * (2 * (V * e₁ * tO ^ 2 + (V * l₂ * tO ^ 2 + B * x * tO ^ 2)) / (E ^ 2 / ch)) ≤ β := by
    refine le_trans ?_ s3
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [q1, q2, q3]) (one_pos.trans hϱ1).le
  have k5' := k5.trans (mul_le_mul_of_nonneg_right t5 (Real.exp_pos _).le)
  have k6' := k6.trans (mul_le_mul_of_nonneg_right t6 (Real.exp_pos _).le)
  rw [hB, hxe] at k5' k6'
  intro UU Ψ u
  exact ⟨hk5.1.congr (fun _ => rfl) ((Finset.sum_congr (Finset.ext fun Y' => by simp only [Finset.mem_filter]) fun _ _ => rfl).trans_le k5'),
    hk5.2.1.congr (fun _ => rfl) ((Finset.sum_congr (Finset.ext fun Y' => by simp only [Finset.mem_filter]) fun _ _ => rfl).trans_le k6'), hk5.2.2⟩

end CoreLean.WilsonLoop

end
