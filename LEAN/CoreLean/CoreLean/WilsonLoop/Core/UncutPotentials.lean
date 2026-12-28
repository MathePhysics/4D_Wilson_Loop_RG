module

public import CoreLean.LAVIs
public import CoreLean.WilsonLoop.Core.OuterSecondEntry
public import CoreLean.WilsonLoop.Core.UncutPairGauge
public import CoreLean.WilsonLoop.Core.UncutPairHolo
public import CoreLean.WilsonLoop.Core.UncutSplitting

/-!
# The potentials of the uncut walks at a pair

Core, `lem:component-weight`(iv), proof, "The pairs": the potential of a domain `Y` is defined at a pair whose gauge field `F` is regular on the supports of the walks, and not
necessarily in the axial gauge, by its value at the transform of the pair and of the outer field by the axial representative of `F` (`lem:axial-representative`). It is
bounded, it is invariant under gauge transformations and reads the pair on `Y^∼` only, it does not depend on the splitting `e^{ia₀A'}F` of the configuration, it is holomorphic in the forms of the pair and in the outer field, it depends on the forms `K`, `ψ`, and
`p` through the second entry `D^*_UK + D_Uψ + p` at the interior bonds of `Y` only, and at a gauge field in
the axial gauge it is the potential formed with any choice of the forms `𝒜` and of the transformations `w` (`exists_uncutPotentials`).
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

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
theorem norm_pi_Ad {κ : Type*} [Fintype κ] {g : GLN} (hg : g ∈ G.carrier) (f : κ → Mat) : ‖fun i => Ad g (f i)‖ = ‖f‖ := by
  have h : ∀ i, ‖Ad g (f i)‖₊ = ‖f i‖₊ := fun i => NNReal.eq (GaugeGroup.opNorm_Ad hg (f i))
  rw [Pi.norm_def, Pi.norm_def]
  simp only [h]

/-- **The forms of a pair with the numbers `n'` and `γ₀` on the sets of a family** (Core, `lem:component-weight`(iv)). -/
structure DomainSeq.PairForms {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (G : GaugeGroup N)
    (F₀ : Config N (SequenceAverages.N0 D.toSeqDom)) (βd n' γ₀ : ℝ) (𝒲 : Set (Finset (Site S.size))) (A' : Form1 N (SequenceAverages.N0 D.toSeqDom))
    (K' : Form2 N (SequenceAverages.N0 D.toSeqDom)) (ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)) (p : Form1 N (SequenceAverages.N0 D.toSeqDom)) : Prop where
  memA : ∀ μ x, A' μ x ∈ G.lieC
  memK : ∀ μ ν x, K' μ ν x ∈ G.lieC
  memψ : ∀ x, ψ x ∈ G.lieC
  memp : ∀ μ x, p μ x ∈ G.lieC
  skew : ∀ μ ν x, K' ν μ x = -K' μ ν x
  vector : ∀ W ∈ 𝒲, ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
    vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) F₀ A' q x‖ ≤ n'
  second : ∀ W ∈ 𝒲, LocalSizeAt (S := D.toSeqDom) (S.toTorus W) F₀ βd γ₀ K' ψ p

omit [CompactSpace G.carrier] in
/-- **A gauge transformation with values in `G` keeps the numbers of the forms.** -/
theorem DomainSeq.PairForms.gauge {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified)
    {F₀ : Config N (SequenceAverages.N0 D.toSeqDom)} {βd n' γ₀ : ℝ} {𝒲 : Set (Finset (Site S.size))} {A' : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {K' : Form2 N (SequenceAverages.N0 D.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)} {p : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (h : D.PairForms G F₀ βd n' γ₀ 𝒲 A' K' ψ p) {u : Site (SequenceAverages.N0 D.toSeqDom) → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    D.PairForms G (F₀.gauge u) βd n' γ₀ 𝒲 (AdF1 u A') (AdF2 u K') (AdF0 u ψ) (AdF1 u p) where
  memA μ x := GaugeGroup.Ad_mem_lieC hG (hcx (hu x)) (h.memA μ x)
  memK μ ν x := GaugeGroup.Ad_mem_lieC hG (hcx (hu x)) (h.memK μ ν x)
  memψ x := GaugeGroup.Ad_mem_lieC hG (hcx (hu x)) (h.memψ x)
  memp μ x := GaugeGroup.Ad_mem_lieC hG (hcx (hu x)) (h.memp μ x)
  skew μ ν x := by
    change Ad (u x) (K' ν μ x) = -Ad (u x) (K' μ ν x)
    rw [h.skew μ ν x, Ad_neg]
  vector W hW x hx := by
    have h1 : (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F₀.gauge u) (AdF1 u A') q x) =
        fun q => Ad (u x) (Transports.gradU (PairConcrete.aC D.toSeqDom) F₀ A' q x) := funext fun q => congrFun (Dfw_gauge _ F₀ u q.1 (A' q.2)) x
    rw [h1, norm_pi_Ad (hu x)]
    exact (congrArg (fun q => vectorBlockSpacing D.toSeqDom x * q + _) (norm_pi_Ad (hu x) fun μ => A' μ x)).trans_le (h.vector W hW x hx)
  second W hW := localSizeAt_gauge hu (h.second W hW)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The second entry of the quadruple of a pair** is `D^*_UK + D_Uψ + p`, formed with the gauge field of the pair. -/
theorem quadJ_pairRemainder (S : SeqDom) (U V : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) : (⟨V, K, ψ, pairRemainder S Set.univ U V K ψ p⟩ : Quad S N).J = (⟨U, K, ψ, p⟩ : Quad S N).J := by
  funext μ x
  have h : IsInteriorBond S Set.univ μ x := ⟨⟨mem_univ _, mem_univ _⟩, fun ν _ => ⟨⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩, mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩⟩
  simp only [Quad.J, pairRemainder, Pi.add_apply, ite_eq_left h]
  abel

/-- **The potentials of the uncut walks at a pair** (see the module documentation). -/
theorem MinimiserConstants.exists_uncutPotentials [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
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
    ∃ Nu : GField G S.size → Form1 N (SequenceAverages.N0 D.toSeqDom) → Form2 N (SequenceAverages.N0 D.toSeqDom) → Form0 N (SequenceAverages.N0 D.toSeqDom) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → (SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat) → ℂ,
      -- the bound
      (∀ F, Reg F → ∀ n' γ₀, Small n' γ₀ → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p → ∀ κ : ℝ, 0 ≤ κ → 2 ^ 17 * (3 * (κ + 1)) ≤ f.δI * (S.L : ℝ) ^ e →
        ∀ φ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat, (∀ c ∉ A.outerSet Sb, φ c = 0) → ∀ t : ℝ, 0 ≤ t →
          (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ cubeSet A.cubes Y → ‖φ c‖ ≤ t) →
        ‖Nu F A' K' ψ p φ‖ ≤ 2 ^ 9 * (8 * ((S.L : ℝ) ^ e) ^ 4) * ((3 * (C₃ * (2 * S.L * n')) +
          (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n'))))) *
          (countND f.RW * f.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) * (8 * (walkSeq D.toSeqDom n mw hmw hC).toContSeq.c1 (1 / 2) (f.δI / 8)) *
          Real.exp (45 * (κ + 1)) * t) * t * Real.exp (-(κ * A.cubes.linSize Y))) ∧
      -- the invariance and the locality
      (∀ F F', Reg F → Reg F' → ∀ s : Site S.size → G.carrier, EqOnBondsIn W₀ F' (F.gauge s) → ∀ n' γ₀, Small n' γ₀ → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p →
        ∀ B' K₂ ψ₂ p₂, Adm F' n' γ₀ B' K₂ ψ₂ p₂ →
        let sT : Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun x => (s (x.cast D.size_eq_N0.symm) : GLN)
        (∀ μ x, x ∈ W₁ → x + unit _ μ ∈ W₁ → B' μ x = AdF1 sT A' μ x) →
        (∀ μ ν x, x ∈ W₁ → x + unit _ μ ∈ W₁ → x + unit _ ν ∈ W₁ → x + unit _ μ + unit _ ν ∈ W₁ → K₂ μ ν x = AdF2 sT K' μ ν x) →
        (∀ x ∈ W₁, ψ₂ x = AdF0 sT ψ x) → (∀ μ x, x ∈ W₁ → x + unit _ μ ∈ W₁ → p₂ μ x = AdF1 sT p μ x) →
        ∀ φ φ₂, (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ A.uncutSet Sb Yc Y →
          φ₂ c = Ad (sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)) → Nu F' B' K₂ ψ₂ p₂ φ₂ = Nu F A' K' ψ p φ) ∧
      -- the holomorphy
      (∀ F, Reg F → ∀ n' γ₀, Small n' γ₀ → ∀ {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}, IsOpen 𝓛 → ∀ A' K' ψ p φ,
        (∀ l ∈ 𝓛, AnalyticAt ℂ A' l ∧ AnalyticAt ℂ K' l ∧ AnalyticAt ℂ ψ l ∧ AnalyticAt ℂ p l ∧ AnalyticAt ℂ φ l) →
        (∀ l ∈ 𝓛, Adm F n' γ₀ (A' l) (K' l) (ψ l) (p l)) → ∀ l ∈ 𝓛, AnalyticAt ℂ (fun l => Nu F (A' l) (K' l) (ψ l) (p l) (φ l)) l) ∧
      -- the dependence on the second entry
      (∀ F, Reg F → ∀ n' γ₀, Small n' γ₀ → 32 * S.L ≤ f.RX + 9 → ∀ A' K' ψ p K₂ ψ₂ p₂, Adm F n' γ₀ A' K' ψ p → Adm F n' γ₀ A' K₂ ψ₂ p₂ →
        (∀ μ x, SupportCont.Six (LatticePaths.PlaqIn (A.uncutSet Sb Yc Y)) μ x →
          (⟨F.toConfig.cast D.size_eq_N0, K₂, ψ₂, p₂⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N).J μ x =
            (⟨F.toConfig.cast D.size_eq_N0, K', ψ, p⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N).J μ x) → ∀ φ, Nu F A' K₂ ψ₂ p₂ φ = Nu F A' K' ψ p φ) ∧
      -- the independence of the splitting of the configuration
      (∀ F F', Reg F → Reg F' → ∀ s : Site S.size → G.carrier, ∀ n' γ₀, Small n' γ₀ → 32 * S.L ≤ f.RX + 9 → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p →
        ∀ B' K₂ ψ₂ p₂, Adm F' n' γ₀ B' K₂ ψ₂ p₂ →
        let sT : Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun x => (s (x.cast D.size_eq_N0.symm) : GLN)
        (∀ ν y, y ∈ W₁ → y + unit _ ν ∈ W₁ → AverageHolo.moveC (F'.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • B') ν y =
          ((AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A')).gauge sT) ν y) →
        GridMaps.JAgree (A.uncutSet Sb Yc Y) ((Φ F A' K' ψ p).gauge sT) (Φ F' B' K₂ ψ₂ p₂) →
        ∀ φ φ₂, (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ A.uncutSet Sb Yc Y →
          φ₂ c = Ad (sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)) → Nu F' B' K₂ ψ₂ p₂ φ₂ = Nu F A' K' ψ p φ) ∧
      -- the value at a gauge field in the axial gauge
      ∀ F, Reg F → (∀ W ∈ 𝒲, ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
        ∃ (𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
          (w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN),
          (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) ∧
          ∀ n' γ₀, Small n' γ₀ → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p →
            (∀ φ, Nu F A' K' ψ p φ = A.uncutPot Sb comp Yc Y (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A') φ) ∧ A.IsUncut Sb Yc Y (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A')
              (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n')))) (C₃ * (2 * S.L * n')) := by
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨c5', B2', m₁, hc5, hB2, H₀⟩ := MinimiserConstants.exists_isUncut_pair (N := N) hr hG L hL28 hLo
  obtain ⟨ch, hch, HH⟩ := exists_uncutPot_pair_analytic (N := N) hr hG L (by omega)
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨e₀, H₁⟩ := H₀ K hK
  obtain ⟨e₁, G₁⟩ := MinimiserConstants.exists_uncutPot_gauge (N := N) hr hG L (by omega) K hK
  obtain ⟨e₂, G₂⟩ := MinimiserConstants.exists_uncutPot_splitting (N := N) hr hr.pos hG L (by omega) K hK
  refine ⟨max e₀ (max e₁ e₂), fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, H⟩ := H₁ eMc ((le_max_left _ _).trans heMc)
  obtain ⟨cg, hcg, HG⟩ := G₁ eMc ((le_max_left _ _).trans ((le_max_right _ _).trans heMc))
  obtain ⟨c₃, hc₃, HS⟩ := G₂ eMc ((le_max_right _ _).trans ((le_max_right _ _).trans heMc))
  refine ⟨min c₀ (min (c₁ / 11) (min cg (min ch c₃))), C₀, C₁, C₂, C₃, c₁, lt_min hc₀ (lt_min (by linarith only [hc₁]) (lt_min hcg (lt_min hch hc₃))), hC₀, hC₁, hC₂, hC₃, hc₁, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ hee h10 rM f mw hmw hC γ CD ΩD _ A hsz hm₁ hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg α hα hαc
    n1 n2 n3 n4 c hc hCα c' hc' Sb hγr hSb κc comp Yc Y 𝒲 Reg Small Φ Z U Ψ u Adm W₀ W₁
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hLr : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hαcg : α ≤ cg := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαch : α ≤ ch := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hαc₃ : α ≤ c₃ := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- the axial representative
  let g : GField G S.size → Site S.size → G.carrier := fun F => ⇑(D.axialRep P.𝔱 P.hr F)
  let gT : GField G S.size → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun F x => (g F (x.cast D.size_eq_N0.symm) : GLN)
  have hgT : ∀ F x, gT F x ∈ G.carrier := fun F x => (g F _).2
  let Ax : GField G S.size → Prop := fun F => ∀ W ∈ 𝒲, ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1
  have hAx : ∀ F : GField G S.size, Ax (F.gauge (g F)) := fun F W _ x _ l hl => (isAxialGauge_iff D P.𝔱 P.hr).1 (isAxialGauge_gauge_axialRep F) x l hl
  have hRegG : ∀ F, Reg F → ∀ s : Site S.size → G.carrier, Reg (F.gauge s) := fun F hF s W hW => ⟨(hF W hW).1, gauge_mem_regularFields (hF W hW).2 s⟩
  have hR3 : ∀ F, Reg F → Ax F → ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
      W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1 := fun F hF hA ι X hX =>
    ⟨(hF _ ⟨ι, X, hX, rfl⟩).1, (hF _ ⟨ι, X, hX, rfl⟩).2, hA _ ⟨ι, X, hX, rfl⟩⟩
  -- the configurations of the walks at each gauge field in the axial gauge
  have hex : ∀ F : GField G S.size, ∃ (𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
      (w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN), Reg F → Ax F →
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) ∧
      ∀ n' γ₀, Small n' γ₀ → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p → ∀ Y', A.IsUncut Sb Yc Y' (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A')
        (2 / (c' / ((S.L : ℝ) ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * S.L * n')))) (C₃ * (2 * S.L * n')) := fun F => by
    by_cases h : Reg F ∧ Ax F
    · obtain ⟨𝒜, w, h1, h2⟩ := H hSL D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ hee h10 A hsz hm₁ hc0 hc1 hc2 hc3 hc48 hγ hβ βd hββ hβd hg hα (hαc.trans (min_le_left _ _))
        n1 n2 n3 n4 c hc hCα c' hc' Sb Yc (hR3 F h.1 h.2)
      exact ⟨𝒜, w, fun _ _ => ⟨h1, fun n' γ₀ hs A' K' ψ p hp => h2 A' K' ψ p n' γ₀ hs.1 hs.2.1 hp.1.memA hp.1.memK hp.1.memψ hp.1.memp hp.1.skew
        (fun ι X hX => ⟨hp.1.vector _ ⟨ι, X, hX, rfl⟩, hp.1.second _ ⟨ι, X, hX, rfl⟩⟩) (hs.2.2.1.trans (min_le_left _ _)) hs.2.2.2.1 hs.2.2.2.2.1⟩⟩
    · exact ⟨fun _ _ => 0, fun _ _ _ => 1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose 𝒜 w hAw using hex
  -- the transforms of the pairs
  have hcast : ∀ (F : GField G S.size) (s : Site S.size → G.carrier), (F.gauge s).toConfig.cast D.size_eq_N0 = (F.toConfig.cast D.size_eq_N0).gauge fun x => (s (x.cast D.size_eq_N0.symm) : GLN) := fun F s => by
    rw [show (F.gauge s).toConfig = F.toConfig.gauge (fun x => (s x : GLN)) from rfl, Config.cast_gauge]
  have hΦg : ∀ (F : GField G S.size) A' K' ψ p, Φ (F.gauge (g F)) (AdF1 (gT F) A') (AdF2 (gT F) K') (AdF0 (gT F) ψ) (AdF1 (gT F) p) = (Φ F A' K' ψ p).gauge (gT F) := fun F A' K' ψ p => by
    have hV : AverageHolo.moveC ((F.gauge (g F)).toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • AdF1 (gT F) A') =
        (AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A')).gauge (gT F) := by
      rw [hcast, ← RelativeAverage.moveC_gauge]
      refine congrArg _ (funext fun μ => funext fun x => ?_)
      change PairConcrete.aC D.toSeqDom • Ad (gT F x) (A' μ x) = Ad (gT F x) (PairConcrete.aC D.toSeqDom • A' μ x)
      rw [Ad_smul]
    refine congrArg₂ (fun a b => (⟨a, AdF2 (gT F) K', AdF0 (gT F) ψ, b⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N)) hV ?_
    rw [hV, hcast]
    exact pairRemainder_gauge D.toSeqDom Set.univ _ _ K' ψ p (gT F)
  have hAdmg : ∀ F n' γ₀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p → Adm (F.gauge (g F)) n' γ₀ (AdF1 (gT F) A') (AdF2 (gT F) K') (AdF0 (gT F) ψ) (AdF1 (gT F) p) :=
    fun F n' γ₀ A' K' ψ p h => ⟨by rw [hcast]; exact h.1.gauge hG hcx (hgT F), by rw [hΦg]; exact admissible_QGamXT_gauge hG hcx (hgT F) h.2⟩
  -- the forms of the walks are small
  have hZb : ∀ F, Reg F → ∀ n' γ₀, Small n' γ₀ → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p → ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X →
      ‖Z A' ι‖ < cg * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z A' ι‖ < ch * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z A' ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹ := fun F hF n' γ₀ hs A' K' ψ p hp ι X hX => by
    have h1 : ‖Z A' ι‖ < 2 * n' * ((S.L : ℝ) ^ n)⁻¹ := D.norm_cutAd_pairForm_lt hΩ (hF _ ⟨ι, X, hX, rfl⟩).1 hs.1 (F.toConfig.cast D.size_eq_N0) A' (hp.1.vector _ ⟨ι, X, hX, rfl⟩)
    have hLn : (0 : ℝ) < ((S.L : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos (by linarith only [hLr]) n)
    have h2 : 2 * n' ≤ 2 * S.L * n' := by
      have := mul_le_mul_of_nonneg_right hLr hs.1.le
      linarith only [this]
    have h3 := h2.trans hs.2.2.1
    refine ⟨h1.trans_le (mul_le_mul_of_nonneg_right (h3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hLn.le),
      h1.trans_le (mul_le_mul_of_nonneg_right (h3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) hLn.le), ?_⟩
    have h4 : 2 * n' * ((S.L : ℝ) ^ n)⁻¹ = 2 * S.L * n' * ((S.L : ℝ) ^ (n + 1))⁻¹ := by
      have : (S.L : ℝ) ≠ 0 := by linarith only [hLr]
      rw [pow_succ]; field_simp
    rw [h4] at h1
    exact h1.trans_le (mul_le_mul_of_nonneg_right (hs.2.2.1.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith only [hc₁]))) (inv_nonneg.2 (pow_nonneg (by linarith only [hLr]) _)))
  -- the comparison of two choices at two gauge fields in the axial gauge
  have hcmp : ∀ F F', Reg F → Reg F' → Ax F → Ax F' → ∀ s : Site S.size → G.carrier, EqOnBondsIn W₀ F' (F.gauge s) → ∀ n' γ₀, Small n' γ₀ → ∀ A' K' ψ p, Adm F n' γ₀ A' K' ψ p →
      ∀ B' K₂ ψ₂ p₂, Adm F' n' γ₀ B' K₂ ψ₂ p₂ →
      let sT : Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun x => (s (x.cast D.size_eq_N0.symm) : GLN)
      (∀ μ x, x ∈ W₁ → x + unit _ μ ∈ W₁ → B' μ x = AdF1 sT A' μ x) →
      (∀ μ ν x, x ∈ W₁ → x + unit _ μ ∈ W₁ → x + unit _ ν ∈ W₁ → x + unit _ μ + unit _ ν ∈ W₁ → K₂ μ ν x = AdF2 sT K' μ ν x) →
      (∀ x ∈ W₁, ψ₂ x = AdF0 sT ψ x) → (∀ μ x, x ∈ W₁ → x + unit _ μ ∈ W₁ → p₂ μ x = AdF1 sT p μ x) →
      ∀ φ φ₂, (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ A.uncutSet Sb Yc Y →
        φ₂ c = Ad (sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)) →
      A.uncutPot Sb comp Yc Y (Φ F' B' K₂ ψ₂ p₂) (Ψ F' (𝒜 F') B') (u F' (w F') B') φ₂ = A.uncutPot Sb comp Yc Y (Φ F A' K' ψ p) (Ψ F (𝒜 F) A') (u F (w F) A') φ := by
    intro F F' hF hF' hA hA' s hs n' γ₀ hsm A' K' ψ p hp B' K₂ ψ₂ p₂ hp₂ sT e1 e2 e3 e4 φ φ₂ hφ
    exact HG hSL D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ hn hΩ A Sb hb comp Yc hg hα hαcg s
      (fun ι X hX => ⟨(hR3 F hF hA ι X hX).1, (hR3 F hF hA ι X hX).2, (hR3 F' hF' hA' ι X hX).2⟩) hc₁ (hAw F hF hA).1 (hAw F' hF' hA').1 A' B' K' K₂ ψ ψ₂ p p₂ hp.1.memA
      (fun ι X hX => ⟨(hZb F hF n' γ₀ hsm A' K' ψ p hp ι X hX).1, (hZb F hF n' γ₀ hsm A' K' ψ p hp ι X hX).2.2⟩) Y hs e1 e2 e3 e4 hp.2 hp₂.2
      ((hAw F hF hA).2 n' γ₀ hsm A' K' ψ p hp Y) ((hAw F' hF' hA').2 n' γ₀ hsm B' K₂ ψ₂ p₂ hp₂ Y) φ φ₂ hφ
  let φg : GField G S.size → (SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat) → SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat := fun F φ c =>
    Ad (gT F (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)
  refine ⟨fun F A' K' ψ p φ => A.uncutPot Sb comp Yc Y (Φ (F.gauge (g F)) (AdF1 (gT F) A') (AdF2 (gT F) K') (AdF0 (gT F) ψ) (AdF1 (gT F) p))
    (Ψ (F.gauge (g F)) (𝒜 (F.gauge (g F))) (AdF1 (gT F) A')) (u (F.gauge (g F)) (w (F.gauge (g F))) (AdF1 (gT F) A')) (φg F φ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the bound
    intro F hF n' γ₀ hsm A' K' ψ p hp κ hκ hκM φ hφo t ht hφt
    have hp' := hAdmg F n' γ₀ A' K' ψ p hp
    have hc0' : 0 < c := (mul_pos hC₀ hα).trans hCα
    have hsum : 0 < (S.L : ℝ) ^ 3 * α + n' + γ₀ := by
      have h1 : 0 < (S.L : ℝ) ^ 3 * α := mul_pos (pow_pos (by linarith only [hLr]) 3) hα
      linarith only [h1, hsm.1, hsm.2.1]
    have hc0'' : 0 < c' := hsum.trans hsm.2.2.2.2.1
    have hn0 : 0 < 2 * S.L * n' := mul_pos (by linarith only [hLr]) hsm.1
    refine A.norm_uncutPot_le hb hcx (by positivity) (by positivity) hsm.2.2.2.2.2 hp'.2 (fun Y' _ => (hAw _ (hRegG F hF _) (hAx F)).2 n' γ₀ hsm _ _ _ _ hp' Y') hκ hκM
      (fun c hc => ?_) ht fun c hc => ?_
    · change Ad _ (φ c) = 0
      rw [hφo c hc, BlockAverageTransports.Ad_zero]
    · exact (GaugeGroup.opNorm_Ad (hgT F _) (φ c)).trans_le (hφt c hc)
  · -- the invariance and the locality
    intro F F' hF hF' s hs n' γ₀ hsm A' K' ψ p hp B' K₂ ψ₂ p₂ hp₂ sT e1 e2 e3 e4 φ φ₂ hφ
    let v : Site S.size → G.carrier := fun x => g F' x * s x * (g F x)⁻¹
    have hv : ∀ x (X : Mat), Ad (gT F' x) (Ad (sT x) X) = Ad ((v (x.cast D.size_eq_N0.symm) : G.carrier) : GLN) (Ad (gT F x) X) := fun x X => by
      rw [← Ad_mul, ← Ad_mul]
      congr 1
      change _ = ((g F' _ : GLN) * (s _ : GLN) * (g F _ : GLN)⁻¹) * (g F _ : GLN)
      rw [inv_mul_cancel_right]
    refine hcmp _ _ (hRegG F hF _) (hRegG F' hF' _) (hAx F) (hAx F') v (fun b hb => ?_) n' γ₀ hsm _ _ _ _ (hAdmg F n' γ₀ A' K' ψ p hp) _ _ _ _ (hAdmg F' n' γ₀ B' K₂ ψ₂ p₂ hp₂)
      (fun μ x h1 h2 => ?_) (fun μ ν x h1 h2 h3 h4 => ?_) (fun x h1 => ?_) (fun μ x h1 h2 => ?_) _ _ fun c hc => ?_
    · have h1 : F' b.1 b.2 = s b.2 * F b.1 b.2 * (s (b.2 + unit _ b.1))⁻¹ := hs b hb
      change g F' b.2 * F' b.1 b.2 * (g F' (b.2 + unit _ b.1))⁻¹ =
        (g F' b.2 * s b.2 * (g F b.2)⁻¹) * (g F b.2 * F b.1 b.2 * (g F (b.2 + unit _ b.1))⁻¹) * (g F' (b.2 + unit _ b.1) * s (b.2 + unit _ b.1) * (g F (b.2 + unit _ b.1))⁻¹)⁻¹
      rw [h1]
      group
    · exact (congrArg (Ad (gT F' x)) (e1 μ x h1 h2)).trans (hv x _)
    · exact (congrArg (Ad (gT F' x)) (e2 μ ν x h1 h2 h3 h4)).trans (hv x _)
    · exact (congrArg (Ad (gT F' x)) (e3 x h1)).trans (hv x _)
    · exact (congrArg (Ad (gT F' x)) (e4 μ x h1 h2)).trans (hv x _)
    · exact (congrArg (Ad (gT F' _)) (hφ c hc)).trans (hv _ _)
  · -- the holomorphy
    intro F hF n' γ₀ hsm Pr _ _ 𝓛 h𝓛 A' K' ψ p φ han hp l₀ hl₀
    have hF1 := hRegG F hF (g F)
    have hAd : ∀ (h : GLN) {q : Pr → Mat} {l}, AnalyticAt ℂ q l → AnalyticAt ℂ (fun l => Ad h (q l)) l := fun h q l hq =>
      Ad_family_analyticAt (W := fun _ => h) analyticAt_const analyticAt_const hq
    have hc0' : 0 < c := (mul_pos hC₀ hα).trans hCα
    have hsum : 0 < (S.L : ℝ) ^ 3 * α + n' + γ₀ := by
      have h1 : 0 < (S.L : ℝ) ^ 3 * α := mul_pos (pow_pos (by linarith only [hLr]) 3) hα
      linarith only [h1, hsm.1, hsm.2.1]
    have hc0'' : 0 < c' := hsum.trans hsm.2.2.2.2.1
    have hn0 : 0 < 2 * S.L * n' := mul_pos (by linarith only [hLr]) hsm.1
    exact HH hSL (by omega) D P hPr hPt (by omega) hn A Sb hb comp Yc hg hα hαch (hR3 _ hF1 (hAx F)) hc₁ (hAw _ hF1 (hAx F)).1 h𝓛
      (A' := fun l => AdF1 (gT F) (A' l)) (K' := fun l => AdF2 (gT F) (K' l)) (ψ := fun l => AdF0 (gT F) (ψ l)) (p := fun l => AdF1 (gT F) (p l)) (φ := fun l => φg F (φ l))
      (fun l hl => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := han l hl
        exact ⟨analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => hAd _ (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 a1 μ) x),
          analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => hAd _ (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 a2 μ) ν) x),
          analyticAt_pi_iff.2 fun x => hAd _ (analyticAt_pi_iff.1 a3 x),
          analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => hAd _ (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 a4 μ) x),
          analyticAt_pi_iff.2 fun c => hAd _ (analyticAt_pi_iff.1 a5 c)⟩)
      (fun l hl => have h := (hAdmg F n' γ₀ _ _ _ _ (hp l hl)).1; ⟨h.memA, h.memK, h.memψ, h.memp⟩)
      (fun l hl ι X hX => (hZb _ hF1 n' γ₀ hsm _ _ _ _ (hAdmg F n' γ₀ _ _ _ _ (hp l hl)) ι X hX).2) Y (by positivity) (by positivity) hsm.2.2.2.2.2
      (fun l hl => (hAdmg F n' γ₀ _ _ _ _ (hp l hl)).2) (fun l hl => (hAw _ hF1 (hAx F)).2 n' γ₀ hsm _ _ _ _ (hAdmg F n' γ₀ _ _ _ _ (hp l hl)) Y) l₀ hl₀
  · -- the dependence on the second entry
    intro F hF n' γ₀ hsm hRX A' K' ψ p K₂ ψ₂ p₂ hp hp₂ hJ φ
    have hVm : ∀ μ x, AverageHolo.moveC ((F.gauge (g F)).toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • AdF1 (gT F) A') μ x ∈ G.complexified :=
      RetainedSmallField.moveC_mem_complexified hcx _ ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)) _ fun μ x =>
        (GaugeGroup.lieCSubmodule hG).smul_mem _ ((hAdmg F n' γ₀ _ _ _ _ hp).1.memA μ x)
    have hO : ∀ K ψ p, Adm F n' γ₀ A' K ψ p → VOk G (Φ (F.gauge (g F)) (AdF1 (gT F) A') (AdF2 (gT F) K) (AdF0 (gT F) ψ) (AdF1 (gT F) p)) := fun K ψ p h =>
      ⟨hVm, (hAdmg F n' γ₀ _ _ _ _ h).1.skew⟩
    have hJg : ∀ K ψ p μ x, (Φ (F.gauge (g F)) (AdF1 (gT F) A') (AdF2 (gT F) K) (AdF0 (gT F) ψ) (AdF1 (gT F) p)).J μ x =
        Ad (gT F x) ((⟨F.toConfig.cast D.size_eq_N0, K, ψ, p⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N).J μ x) := fun K ψ p μ x =>
      (congrFun (congrFun (congrArg Quad.J (hΦg F A' K ψ p)) μ) x).trans ((congrFun (congrFun (J_gauge (Φ F A' K ψ p) (gT F)) μ) x).trans
        (congrArg (Ad (gT F x)) (congrFun (congrFun (quadJ_pairRemainder D.toSeqDom _ _ K ψ p) μ) x)))
    exact A.uncutPot_eq_of_jAgree hRX (hO _ _ _ hp) (hO _ _ _ hp₂) ((hAdmg F n' γ₀ _ _ _ _ hp).2.mono A.uncutSet_subset)
      ((hAdmg F n' γ₀ _ _ _ _ hp₂).2.mono A.uncutSet_subset) rfl
      (fun μ x hx => (hJg K₂ ψ₂ p₂ μ x).trans ((congrArg (Ad (gT F x)) (hJ μ x hx)).trans (hJg K' ψ p μ x).symm)) _ _ _
  · -- the independence of the splitting
    intro F F' hF hF' s n' γ₀ hsm hRX A' K' ψ p hp B' K₂ ψ₂ p₂ hp₂ sT hV hJ φ φ₂ hφ
    let v : Site S.size → G.carrier := fun x => g F' x * s x * (g F x)⁻¹
    let vT : Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun x => (v (x.cast D.size_eq_N0.symm) : GLN)
    have hvT : ∀ x, gT F' x * sT x = vT x * gT F x := fun x => by
      change _ = ((g F' _ : GLN) * (s _ : GLN) * (g F _ : GLN)⁻¹) * (g F _ : GLN)
      rw [inv_mul_cancel_right]
    have hv : ∀ x (X : Mat), Ad (gT F' x) (Ad (sT x) X) = Ad (vT x) (Ad (gT F x) X) := fun x X => by rw [← Ad_mul, ← Ad_mul, hvT]
    have hO : ∀ F A' K ψ p, Adm F n' γ₀ A' K ψ p → VOk G (Φ (F.gauge (g F)) (AdF1 (gT F) A') (AdF2 (gT F) K) (AdF0 (gT F) ψ) (AdF1 (gT F) p)) := fun F A' K ψ p h =>
      ⟨RetainedSmallField.moveC_mem_complexified hcx _ ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)) _ fun μ x =>
        (GaugeGroup.lieCSubmodule hG).smul_mem _ ((hAdmg F n' γ₀ _ _ _ _ h).1.memA μ x), (hAdmg F n' γ₀ _ _ _ _ h).1.skew⟩
    have h1 := hAdmg F n' γ₀ A' K' ψ p hp
    have h2 := hAdmg F' n' γ₀ B' K₂ ψ₂ p₂ hp₂
    have hR := hR3 _ (hRegG F hF (g F)) (hAx F)
    have hR' := hR3 _ (hRegG F' hF' (g F')) (hAx F')
    have hn3 : 2 * n' ≤ 2 * S.L * n' := by
      have := mul_le_mul_of_nonneg_right hLr hsm.1.le
      linarith only [this]
    refine HS hSL D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ hn hΩ A hRX Sb hb comp Yc hg hα.le hαc₃ v
      (fun ι X hX => ⟨(hR ι X hX).1, ⟨(hR ι X hX).2.1.1, (hR ι X hX).2.2⟩, (hR' ι X hX).2.1.1, (hR' ι X hX).2.2⟩) hc₁ (hAw _ (hRegG F hF _) (hAx F)).1 (hAw _ (hRegG F' hF' _) (hAx F')).1
      hsm.1 ?_ ?_ h1.1.memA h2.1.memA (fun ι X hX x hx => ⟨h1.1.vector _ ⟨ι, X, hX, rfl⟩ x hx, le_trans ?_ (h2.1.vector _ ⟨ι, X, hX, rfl⟩ x hx)⟩) Y ?_ _ _ _ _ _ _
      (hO _ _ _ _ _ hp) (hO _ _ _ _ _ hp₂) h1.2 h2.2 ?_ ((hAw _ (hRegG F hF _) (hAx F)).2 n' γ₀ hsm _ _ _ _ h1 Y) ((hAw _ (hRegG F' hF' _) (hAx F')).2 n' γ₀ hsm _ _ _ _ h2 Y) _ _ fun c hc => ?_
    · have := hsm.2.2.1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      linarith only [this, hn3, hsm.1]
    · have := hsm.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [this, hc₁]
    · exact le_add_of_nonneg_right (by positivity)
    · intro ν y hy hy'
      have e1 := congrFun (congrFun (congrArg Quad.U (hΦg F A' K' ψ p)) ν) y
      have e2 := congrFun (congrFun (congrArg Quad.U (hΦg F' B' K₂ ψ₂ p₂)) ν) y
      have e3 : ∀ a b c d q : GLN, a * (b * q * d⁻¹) * c⁻¹ = (a * b) * q * (c * d)⁻¹ := fun a b c d q => by group
      have e4 := congrArg (fun q => gT F' y * q * (gT F' (y + unit (SequenceAverages.N0 D.toSeqDom) ν))⁻¹) (hV ν y hy hy')
      have e5 := congrArg₂ (fun a b => a * AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A') ν y * b⁻¹) (hvT y) (hvT (y + unit (SequenceAverages.N0 D.toSeqDom) ν))
      have e6 := congrArg (fun q => vT y * q * (vT (y + unit (SequenceAverages.N0 D.toSeqDom) ν))⁻¹) e1
      exact e2.trans (e4.trans ((e3 _ _ _ _ _).trans (e5.trans ((e3 _ _ _ _ _).symm.trans e6.symm))))
    · intro μ x hx
      have e1 := (congrFun (congrFun (congrArg Quad.J (hΦg F A' K' ψ p)) μ) x).trans (congrFun (congrFun (J_gauge (Φ F A' K' ψ p) (gT F)) μ) x)
      have e2 := (congrFun (congrFun (congrArg Quad.J (hΦg F' B' K₂ ψ₂ p₂)) μ) x).trans (congrFun (congrFun (J_gauge (Φ F' B' K₂ ψ₂ p₂) (gT F')) μ) x)
      have e3 := congrFun (congrFun (J_gauge (Φ (F.gauge (g F)) (AdF1 (gT F) A') (AdF2 (gT F) K') (AdF0 (gT F) ψ) (AdF1 (gT F) p)) vT) μ) x
      have e4 := (hJ μ x hx).trans (congrFun (congrFun (J_gauge (Φ F A' K' ψ p) sT) μ) x)
      exact e2.trans ((congrArg (Ad (gT F' x)) e4).trans ((hv x _).trans ((congrArg (Ad (vT x)) e1).symm.trans e3.symm)))
    · exact (congrArg (Ad (gT F' _)) (hφ c hc)).trans (hv _ _)
  · -- the value at a gauge field in the axial gauge
    intro F hF hA
    refine ⟨𝒜 F, w F, (hAw F hF hA).1, fun n' γ₀ hsm A' K' ψ p hp => ⟨fun φ => ?_, (hAw F hF hA).2 n' γ₀ hsm _ _ _ _ hp Y⟩⟩
    exact hcmp F _ hF (hRegG F hF _) hA (hAx F) (g F) (fun _ _ => rfl) n' γ₀ hsm A' K' ψ p hp _ _ _ _ (hAdmg F n' γ₀ A' K' ψ p hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) φ _ fun _ _ => rfl

end WilsonLoop

end CoreLean

end
