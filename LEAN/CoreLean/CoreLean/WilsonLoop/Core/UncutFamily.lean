module

public import CoreLean.WilsonLoop.Core.ComponentRemainder
public import CoreLean.WilsonLoop.Core.UncutMembers

@[expose] public section

/-!
# The potentials of the uncut walks of all domains

Core, `lem:component-weight`(iv): the potentials of the uncut walks are formed with one choice of the forms `𝒜_ι` and of the transformations `w_ι` for each walk `ι`, while the
potential of a domain `Y` is read on the walks in `Y` only. The theorem for one domain is used for the neighbourhoods `Y_c ∩ Y`, and the choices for the domains of the walks form one
choice.

* `WalkFamilies.ActStep.uncutPot_congr_walks`: the potential of `Y` depends on the quadruples and the transformations of the walks with the domain `Y` only.
* `MinimiserConstants.exists_uncutFamily`: the family of the potentials of all domains, on the sets `uncutDom`, with their values at a gauge field in the axial gauge.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete WilsonLoop WilsonLoop.CubeGrid MultiscaleAverages
  WilsonLoop.DomainSeq WalkFamilies.ActStep

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WalkFamilies.ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*}
  {comp : LBond (walkSeq S n mw hmw hC) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}

/-- The walks in `Y` read the parts of the neighbourhoods in `Y` only. -/
theorem uncutSet_inter (Y : Finset A.cubes.Idx) : A.uncutSet Sb (fun X => Yc X ∩ cubeSet A.cubes Y) Y ⊆ A.uncutSet Sb Yc Y :=
  fun _ ⟨ι, X, h1, h2, h3⟩ => ⟨ι, X, h1, h2.trans Set.inter_subset_left, h3⟩

/-- **The potential of `Y` depends on the quadruples and the transformations of the walks with the domain `Y` only.** -/
theorem uncutPot_congr_walks {Y : Finset A.cubes.Idx} (Φ : Quad (walkSeq S n mw hmw hC) N) {Ψ Ψ' : A.outerI Sb → Quad (walkSeq S n mw hmw hC) N}
    {u u' : A.outerI Sb → Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → GLN} (f : LBond (walkSeq S n mw hmw hC) → Mat)
    (h : ∀ ι, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → Ψ ι = Ψ' ι ∧ u ι = u' ι) :
    A.uncutPot Sb comp Yc Y Φ Ψ u f = A.uncutPot Sb comp Yc Y Φ Ψ' u' f := by
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
  refine congrArg (fun Z => ntr (f c * Z)) (congrArg (fun Z => (-(1 / 2) : ℂ) • Z) (tsum_congr fun ι => ?_))
  rw [(h ι.1 ι.2).1, (h ι.1 ι.2).2]

end WalkFamilies.ActStep

namespace WilsonLoop

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The potentials of the uncut walks of all domains** (see the module documentation). -/
theorem MinimiserConstants.exists_uncutFamily [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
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
    ∀ {κc : Type*} (comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))),
    let Small : ℝ → ℝ → Prop := fun n' γ₀ => 0 < n' ∧ 0 ≤ γ₀ ∧ 2 * S.L * n' ≤ c₀ ∧ C₂ * (2 * S.L * n') < c ∧ (S.L : ℝ) ^ 3 * α + n' + γ₀ < c' ∧ C₃ * (2 * S.L * n') ≤ 1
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
    (∀ Y n' γ₀ t, A.uncutDom hg Sb Yc α βd n' γ₀ t Y ⊆ A.cutDom Sb Y t) ∧
    ∃ Nu : Finset A.cubes.Idx → SplitArgs N (walkSeq D.toSeqDom n mw hmw hC) → ℂ,
      (∀ n' γ₀, Small n' γ₀ → 32 * S.L ≤ f.RX + 9 → ∀ κ : ℝ, 0 ≤ κ → 2 ^ 17 * (3 * (κ + 1)) ≤ f.δI * (S.L : ℝ) ^ e → ∀ t : ℝ, 0 ≤ t → ∀ Y,
        IsSplitPotential (T := walkSeq D.toSeqDom n mw hmw hC) G (Site.cast D.size_eq_N0 '' (D.walkSupport hg (A.uncutSet Sb Yc Y) : Set (Site S.size)))
          (cubeSet A.cubes Y ∩ walkZone A.hD f.RW) (A.uncutDom hg Sb Yc α βd n' γ₀ t Y) (Nu Y)
          (2 ^ 9 * (8 * ((S.L : ℝ) ^ e) ^ 4) * ((3 * (C₃ * (2 * S.L * n')) +
          (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n'))))) *
          (countND f.RW * f.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) * (8 * (walkSeq D.toSeqDom n mw hmw hC).toContSeq.c1 (1 / 2) (f.δI / 8)) *
          Real.exp (45 * (κ + 1)) * t) * t * Real.exp (-(κ * A.cubes.linSize Y)))) ∧
      -- the values at a gauge field in the axial gauge
      ∀ F : GField G S.size, (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → D.walkSupport hg (A.outerω Sb ι).X ⊆ D.Ω n ∧
          SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F ∈ regularFields D (D.walkSupport hg (A.outerω Sb ι).X) P.hG α ∧
          ∀ x ∈ D.walkSupport hg (A.outerω Sb ι).X, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
        ∃ (𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
          (w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN),
          (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) ∧
          ∀ n' γ₀ t, Small n' γ₀ → ∀ Y, ∀ y ∈ A.uncutDom hg Sb Yc α βd n' γ₀ t Y, y.U = F.toConfig.cast D.size_eq_N0 →
            Nu Y y = A.uncutPot Sb comp Yc Y y.quad (Ψ F 𝒜 y.A) (u F w y.A) y.φ ∧ A.IsUncut Sb Yc Y y.quad (Ψ F 𝒜 y.A) (u F w y.A)
              (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n')))) (C₃ * (2 * S.L * n')) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H⟩ := MinimiserConstants.exists_isSplitPotential_uncut (N := N) hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, H⟩ := H K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, H⟩ := H eMc heMc
  refine ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ hee h10 rM f mw hmw hC γ CD ΩD _ A hsz hm₁ hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg α hα hαc
    n1 n2 n3 n4 c hc hCα c' hc' Sb hγr hSb κc comp Yc Small Z U Ψ u
  have H' := fun Y : Finset A.cubes.Idx => H hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ hee h10 A hsz hm₁ hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg hα hαc
    n1 n2 n3 n4 c hc hCα c' hc' Sb hγr hSb comp (fun X => Yc X ∩ cubeSet A.cubes Y) Y
  choose h0 h' using H'
  choose Nu h1 h2 using h'
  refine ⟨fun Y n' γ₀ t y ⟨⟨F, a1, a2, a3, a4⟩, a5, a6⟩ => h0 Y n' γ₀ t ⟨F, a1, a2, ⟨a3, a4⟩, a5, a6⟩, Nu, fun n' γ₀ hs hRX κ hκ hκM t ht Y => ?_, fun F hF => ?_⟩
  · refine ((h1 Y n' γ₀ hs hRX κ hκ hκM t ht).mono_sets (Set.image_mono (Finset.coe_subset.2 (D.walkSupport_mono hg (A.uncutSet_inter Y))))
      (Set.subset_inter A.uncutSet_subset A.uncutSet_subset_walkZone)).mono (fun y ⟨⟨F, a1, a2, a3, a4⟩, a5, a6⟩ => ⟨F, a1, a2, ⟨a3, a4⟩, a5, a6⟩) le_rfl
  · -- the choices for the domains of the walks
    have hR : ∀ Y : Finset A.cubes.Idx, ∀ W ∈ A.uncutSupports hg Sb Yc Y, W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α := by
      rintro Y _ ⟨ι, X, hX, rfl⟩
      exact ⟨(hF ι X (hX.trans Set.inter_subset_left)).1, (hF ι X (hX.trans Set.inter_subset_left)).2.1⟩
    have hAx : ∀ Y : Finset A.cubes.Idx, ∀ W ∈ A.uncutSupports hg Sb Yc Y, ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1 := by
      rintro Y _ ⟨ι, X, hX, rfl⟩
      exact (hF ι X (hX.trans Set.inter_subset_left)).2.2
    choose 𝒜 w h3 h4 using fun Y => h2 Y F (hR Y) (hAx Y)
    let dm : A.outerI Sb → Finset A.cubes.Idx := fun ι => (A.outerω Sb ι).dom A.cubes (D.toSeqDom.L ^ n)
    refine ⟨fun ι => 𝒜 (dm ι) ι, fun ι => w (dm ι) ι, fun ι X hX => h3 (dm ι) ι X (Set.subset_inter hX (A.outerω Sb ι).X_subset), fun n' γ₀ t hs Y y hy hU => ?_⟩
    obtain ⟨⟨F', a1, a2, a3, a4⟩, a5, a6⟩ := hy
    obtain ⟨h5, h6⟩ := h4 Y n' γ₀ t hs y ⟨F', a1, a2, ⟨a3, a4⟩, a5, a6⟩ hU
    refine ⟨h5.trans ((A.uncutPot_inter Y _ _ _ _).trans (A.uncutPot_congr_walks _ _ fun ι hι => ?_)), fun ι X hι hX => ?_⟩
    · subst hι
      exact ⟨rfl, rfl⟩
    · subst hι
      exact h6 ι X rfl (Set.subset_inter hX (A.outerω Sb ι).X_subset)

end WilsonLoop

end CoreLean

end
