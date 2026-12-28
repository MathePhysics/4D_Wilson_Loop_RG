module

public import CoreLean.WilsonLoop.Core.SplitCut
public import CoreLean.WilsonLoop.Core.UncutPotentials

@[expose] public section

/-!
# The potentials of the uncut walks, read through a splitting

Core, `lem:component-weight`(iv): the potentials of `MinimiserConstants.exists_uncutPotentials` are potentials which are read through a splitting (`IsSplitPotential`), by their
independence of the splitting.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
theorem toConfig_cast_injective {S : Scales} {m : ℕ} (h : S.size = m) {F F' : GField G S.size} (e : F.toConfig.cast h = F'.toConfig.cast h) : F = F' := by
  funext μ x
  have h1 := congrFun (congrFun e μ) (x.cast h)
  rw [Config.cast_apply_cast, Config.cast_apply_cast] at h1
  exact Subtype.ext h1

/-- The quadruple of a pair over a gauge field is the quadruple of the data. -/
theorem SplitArgs.quad_eq {T : SeqDom} (y : SplitArgs N T) :
    y.quad = ⟨y.config, y.K, y.ψ, pairRemainder T Set.univ y.U y.config y.K y.ψ y.p⟩ := by
  have h : ∀ μ x, y.quad.J μ x = (⟨y.config, y.K, y.ψ, pairRemainder T Set.univ y.U y.config y.K y.ψ y.p⟩ : Quad T N).J μ x := fun μ x => by
    rw [y.quad_J, quadJ_pairRemainder]
    rfl
  refine congrArg (fun p => (⟨y.config, y.K, y.ψ, p⟩ : Quad T N)) (funext fun μ => funext fun x => ?_)
  exact add_left_cancel (h μ x)

/-- **The potentials of the uncut walks are read through a splitting** (see the module documentation). -/
theorem MinimiserConstants.exists_isSplitPotential_uncut [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ C₁ C₂ C₃ c₁ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 1 ≤ C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < c₁ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ → eMc + 6 ≤ e →
      10 * D.toSeqDom.L ^ D.toSeqDom.mM < D.toSeqDom.L ^ D.toSeqDom.mT →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD), (20 + 2 * f.RW) * S.L * S.L ^ mw ≤ S.L ^ (e - 1) → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < f.cGam' → f.cGam' ≤ f.cGam → f.cGam ≤ f.cE → f.cE ≤ f.ccube → f.ccube ≤ 1 / 48 → 0 < γ → 0 < f.β → ∀ βd : ℝ, f.β ≤ βd → βd < 1 →
    ∀ (hg : e + n ≤ S.mT + S.k) {α : ℝ}, 0 < α → α ≤ c₀ →
      ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * (C₁ * α)) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * f.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * (C₁ * α)) ≤ f.cGam' / 2 →
      64 * (S.L : ℝ) ^ 6 * (C₁ * α) ≤ γ → C₁ * α ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (f.cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → C₀ * α < c →
    ∀ c' : ℝ, c' = min f.cGam' γ / (64 * (S.L : ℝ) ^ 3) →
    ∀ (Sb : Set (Bd D.toSeqDom n)), 0 ≤ f.γr → Sb ⊆ bStarO D.toSeqDom n →
    ∀ {κc : Type*} (comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))) (Y : Finset A.cubes.Idx),
    let 𝒲 : Set (Finset (Site S.size)) := {W | ∃ ι X, (A.outerω Sb ι).X ⊆ Yc X ∧ W = D.walkSupport hg (A.outerω Sb ι).X}
    let Reg : GField G S.size → Prop := fun F => ∀ W ∈ 𝒲, W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α
    let Small : ℝ → ℝ → Prop := fun n' γ₀ => 0 < n' ∧ 0 ≤ γ₀ ∧ 2 * S.L * n' ≤ c₀ ∧ C₂ * (2 * S.L * n') < c ∧ (S.L : ℝ) ^ 3 * α + n' + γ₀ < c' ∧ C₃ * (2 * S.L * n') ≤ 1
    let Φ : GField G S.size → Form1 N (SequenceAverages.N0 D.toSeqDom) → Form2 N (SequenceAverages.N0 D.toSeqDom) → Form0 N (SequenceAverages.N0 D.toSeqDom) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun F A' K' ψ p =>
      ⟨AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A'), K', ψ, pairRemainder D.toSeqDom Set.univ (F.toConfig.cast D.size_eq_N0)
        (AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A')) K' ψ p⟩
    let Z : Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun A' ι =>
      cutAd (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) (D.pairForm A')
    let U : GField G S.size → (A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun F 𝒜 A' ι =>
      AverageHolo.moveC (D.walkField P hn hg F (A.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z A' ι))
    let Ψ : GField G S.size → (A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun F 𝒜 A' ι =>
      ⟨U F 𝒜 A' ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U F 𝒜 A' ι)⟩
    let u : GField G S.size → (A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun F w A' ι x =>
      (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z A' ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z A' ι) x
    let Adm : GField G S.size → ℝ → ℝ → Form1 N (SequenceAverages.N0 D.toSeqDom) → Form2 N (SequenceAverages.N0 D.toSeqDom) → Form0 N (SequenceAverages.N0 D.toSeqDom) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → Prop := fun F n' γ₀ A' K' ψ p =>
      D.PairForms G (F.toConfig.cast D.size_eq_N0) βd n' γ₀ 𝒲 A' K' ψ p ∧ A.AdmOn Y (Φ F A' K' ψ p)
    let W₀ : Finset (Site S.size) := D.walkSupport hg (A.uncutSet Sb Yc Y)
    let W₁ : Set (Site (SequenceAverages.N0 D.toSeqDom)) := Site.cast D.size_eq_N0 '' (W₀ : Set (Site S.size))
    let 𝒟 : ℝ → ℝ → ℝ → Set (SplitArgs N (walkSeq D.toSeqDom n mw hmw hC)) := fun n' γ₀ t => {y | ∃ F : GField G S.size, y.U = F.toConfig.cast D.size_eq_N0 ∧ Reg F ∧
      Adm F n' γ₀ y.A y.K y.ψ y.p ∧ (∀ c ∉ A.outerSet Sb, y.φ c = 0) ∧
        ∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ cubeSet A.cubes Y → ‖y.φ c‖ ≤ t}
    (∀ n' γ₀ t, 𝒟 n' γ₀ t ⊆ A.cutDom Sb Y t) ∧
    ∃ Nu : SplitArgs N (walkSeq D.toSeqDom n mw hmw hC) → ℂ,
      (∀ n' γ₀, Small n' γ₀ → 32 * S.L ≤ f.RX + 9 → ∀ κ : ℝ, 0 ≤ κ → 2 ^ 17 * (3 * (κ + 1)) ≤ f.δI * (S.L : ℝ) ^ e → ∀ t : ℝ, 0 ≤ t →
        IsSplitPotential (T := walkSeq D.toSeqDom n mw hmw hC) G W₁ (A.uncutSet Sb Yc Y) (𝒟 n' γ₀ t) Nu
          (2 ^ 9 * (8 * ((S.L : ℝ) ^ e) ^ 4) * ((3 * (C₃ * (2 * S.L * n')) +
          (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n'))))) *
          (countND f.RW * f.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) * (8 * (walkSeq D.toSeqDom n mw hmw hC).toContSeq.c1 (1 / 2) (f.δI / 8)) *
          Real.exp (45 * (κ + 1)) * t) * t * Real.exp (-(κ * A.cubes.linSize Y)))) ∧
      -- the value at a gauge field in the axial gauge
      ∀ F, Reg F → (∀ W ∈ 𝒲, ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
        ∃ (𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
          (w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN),
          (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) ∧
          ∀ n' γ₀ t, Small n' γ₀ → ∀ y ∈ 𝒟 n' γ₀ t, y.U = F.toConfig.cast D.size_eq_N0 →
            Nu y = A.uncutPot Sb comp Yc Y y.quad (Ψ F 𝒜 y.A) (u F w y.A) y.φ ∧ A.IsUncut Sb Yc Y y.quad (Ψ F 𝒜 y.A) (u F w y.A)
              (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n')))) (C₃ * (2 * S.L * n')) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H⟩ := MinimiserConstants.exists_uncutPotentials (N := N) hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, H⟩ := H K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, H⟩ := H eMc heMc
  refine ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ hee h10 rM f mw hmw hC γ CD ΩD _ A hsz hm₁ hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg α hα hαc
    n1 n2 n3 n4 c hc hCα c' hc' Sb hγr hSb κc comp Yc Y 𝒲 Reg Small Φ Z U Ψ u Adm W₀ W₁ 𝒟
  obtain ⟨Nu, N1, -, N3, -, N5, N6⟩ := H hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ hee h10 A hsz hm₁ hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg hα hαc
    n1 n2 n3 n4 c hc hCα c' hc' Sb hγr hSb comp Yc Y
  classical
  -- the gauge field of the data
  let fld : SplitArgs N (walkSeq D.toSeqDom n mw hmw hC) → GField G S.size := fun y =>
    if h : ∃ F : GField G S.size, y.U = F.toConfig.cast D.size_eq_N0 then h.choose else 1
  have hfld : ∀ {y : SplitArgs N (walkSeq D.toSeqDom n mw hmw hC)} {F : GField G S.size}, y.U = F.toConfig.cast D.size_eq_N0 → fld y = F := fun {y F} h => by
    have h1 : ∃ F : GField G S.size, y.U = F.toConfig.cast D.size_eq_N0 := ⟨F, h⟩
    have h2 : fld y = h1.choose := dite_eq_left h1
    rw [h2]
    exact toConfig_cast_injective D.size_eq_N0 (h1.choose_spec.symm.trans h)
  have hquad : ∀ {y : SplitArgs N (walkSeq D.toSeqDom n mw hmw hC)} {F : GField G S.size}, y.U = F.toConfig.cast D.size_eq_N0 → Φ F y.A y.K y.ψ y.p = y.quad := fun {y F} h => by
    rw [y.quad_eq]
    unfold SplitArgs.config
    rw [h]
    rfl
  refine ⟨fun n' γ₀ t y hy => ?_, fun y => Nu (fld y) y.A y.K y.ψ y.p y.φ, fun n' γ₀ hs hRX κ hκ hκM t ht => ⟨fun {Pr _ _ O} hO y hy hm l₀ hl₀ => ?_, fun y hy y' hy' v hv hrel => ?_,
    fun y hy => ?_⟩, fun F hF hA => ?_⟩
  · obtain ⟨F, hU, hR, h1, h2, h3⟩ := hy
    refine ⟨⟨fun μ x => ?_, h1.1.memA, h1.1.memK, h1.1.memψ, h1.1.memp, h1.1.skew⟩, hquad hU ▸ h1.2, h2, h3⟩
    rw [hU]
    exact (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig F) μ x
  · obtain ⟨F, hU, hR, -⟩ := hm l₀ hl₀
    have hUl : ∀ l, (y l).U = F.toConfig.cast D.size_eq_N0 := fun l => (hy.U_eq l l₀).trans hU
    have h1 := N3 F hR n' γ₀ hs hO (fun l => (y l).A) (fun l => (y l).K) (fun l => (y l).ψ) (fun l => (y l).p) (fun l => (y l).φ)
      (fun l hl => ⟨hy.A l hl, (analyticAt_const (v := (y l₀).K)).congr (Filter.Eventually.of_forall fun l' => hy.K_eq l₀ l'),
        (analyticAt_const (v := (y l₀).ψ)).congr (Filter.Eventually.of_forall fun l' => hy.ψ_eq l₀ l'), hy.p l hl, hy.φ l hl⟩) (fun l hl => by
        obtain ⟨F', hU', -, h2, -⟩ := hm l hl
        rwa [toConfig_cast_injective D.size_eq_N0 (hU'.symm.trans (hUl l))] at h2) l₀ hl₀
    refine h1.congr (Filter.Eventually.of_forall fun l => ?_)
    beta_reduce
    rw [hfld (hUl l)]
  · obtain ⟨F, hU, hR, h1, h2, h3⟩ := hy
    obtain ⟨F', hU', hR', h1', h2', h3'⟩ := hy'
    beta_reduce
    rw [hfld hU, hfld hU']
    let s : Site S.size → G.carrier := fun x => ⟨v (x.cast D.size_eq_N0), hv _⟩
    have hs' : v = fun x : Site (SequenceAverages.N0 D.toSeqDom) => (s (x.cast D.size_eq_N0.symm) : GLN) := funext fun x => congrArg v (Site.cast_cast_symm D.size_eq_N0 x).symm
    refine N5 F F' hR hR' s n' γ₀ hs hRX _ _ _ _ h1 _ _ _ _ h1' (fun ν x hx hx' => ?_) (fun μ x hx => ?_) _ _ fun c hc => (hrel.φ c hc).trans (congrArg (fun q => Ad q (y.φ c)) (congrFun hs' _))
    · have h4 := hrel.U ν x hx hx'
      unfold SplitArgs.config at h4
      rw [hU, hU'] at h4
      exact h4.trans (congrFun (congrFun (congrArg (Config.gauge (AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • y.A))) hs') ν) x)
    · have h4 := hrel.J μ x hx
      have e1 : (Φ F' y'.A y'.K y'.ψ y'.p).J μ x = y'.current μ x := (congrFun (congrFun (congrArg Quad.J (hquad hU')) μ) x).trans (y'.quad_J μ x)
      have e2 : (Φ F y.A y.K y.ψ y.p).J μ x = y.current μ x := (congrFun (congrFun (congrArg Quad.J (hquad hU)) μ) x).trans (y.quad_J μ x)
      refine e1.trans (h4.trans ?_)
      refine Eq.trans ?_ (congrFun (congrFun (J_gauge (Φ F y.A y.K y.ψ y.p) _) μ) x).symm
      exact congrArg₂ Ad (congrFun hs' x) e2.symm
  · obtain ⟨F, hU, hR, h1, h2, h3⟩ := hy
    beta_reduce
    rw [hfld hU]
    exact N1 F hR n' γ₀ hs _ _ _ _ h1 κ hκ hκM _ h2 t ht h3
  · obtain ⟨𝒜, w, h1, h2⟩ := N6 F hF hA
    refine ⟨𝒜, w, h1, fun n' γ₀ t hs y hy hU => ?_⟩
    obtain ⟨F', hU', -, h3, -⟩ := hy
    have h4 : F' = F := toConfig_cast_injective D.size_eq_N0 (hU'.symm.trans hU)
    rw [h4] at h3
    obtain ⟨h5, h6⟩ := h2 n' γ₀ hs _ _ _ _ h3
    refine ⟨(congrArg (fun F => Nu F y.A y.K y.ψ y.p y.φ) (hfld hU)).trans ((h5 y.φ).trans ?_), hquad hU ▸ h6⟩
    exact congrArg (fun q => A.uncutPot Sb comp Yc Y q (Ψ F 𝒜 y.A) (u F w y.A) y.φ) (hquad hU)

end WilsonLoop

end CoreLean

end
