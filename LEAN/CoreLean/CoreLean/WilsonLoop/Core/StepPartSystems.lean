module

public import CoreLean.WilsonLoop.Core.StepInnerSystem
public import CoreLean.WilsonLoop.Core.SplitUncut
public import CoreLean.WilsonLoop.Core.ReadDet
public import CoreLean.WilsonLoop.Core.ReadZ

@[expose] public section

/-!
# The arguments near a representative lie in the sets of the parts

Core, the proof of `thm:step-density` ("The domains and part (iii)"), and `def:other-terms`(ii): the arguments of a representative with the strict conditions of a part
lie in the set on which this part is formed.

* `RepArgs.eventually_cutDom`, `RepArgs.eventually_tailDom`: the domains of the potentials of the cut walks and of the tail.
* `DomainSeq.PairForms.eventually`: the bounds of the forms on the sets of a family, for the uncut walks.
* `RepArgs.eventually_smallWith`: the smallness of a configuration for the Jacobian.
* `RepArgs.Represents.mem_split`, `.mem_det`, `.mem_jac`, `.mem_outer`, `.mem_inner`: the sets of the parts.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

variable {N j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The forms on the sets of a family -/

/-- **The bounds of the forms of a pair on the sets of a family hold near a representative** with larger numbers. -/
theorem DomainSeq.PairForms.eventually {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {βd n' γ₀ ε : ℝ} (hε : 0 < ε)
    {𝒲 : Set (Finset (Site S.size))} {x : RepArgs N (SequenceAverages.N0 D.toSeqDom) j} (h : D.PairForms G x.U βd n' γ₀ 𝒲 x.A x.K x.ψ x.p) :
    ∀ᶠ z in 𝓝 (x.coords hG), D.PairForms G x.U βd (n' + ε) (γ₀ + ε) 𝒲 (x.ofCoords z).A x.K x.ψ (x.ofCoords z).p := by
  have h1 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ W : Finset (Site S.size), W ∈ 𝒲 → ∀ y ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)),
      vectorBlockSpacing D.toSeqDom y * ‖fun μ => (x.ofCoords z).A μ y‖ +
        vectorBlockSpacing D.toSeqDom y ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) x.U (x.ofCoords z).A q y‖ ≤ n' + ε :=
    Filter.eventually_all.2 fun W => Filter.eventually_imp_distrib_left.2 fun hW => RepArgs.eventually_vector hε h.memA (h.vector W hW)
  have h2 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ W : Finset (Site S.size), W ∈ 𝒲 → LocalSizeAt (S := D.toSeqDom) (S.toTorus W) x.U βd (γ₀ + ε) x.K x.ψ (x.ofCoords z).p :=
    Filter.eventually_all.2 fun W => Filter.eventually_imp_distrib_left.2 fun hW => RepArgs.eventually_localSize hε h.memp (h.second W hW)
  filter_upwards [h1, h2] with z h1 h2
  exact ⟨fun μ y => (z.1 μ y).2, h.memK, h.memψ, fun μ y => (z.2.1 μ y).2, h.skew, h1, h2⟩

/-! ### The configurations of the Jacobian -/

/-- **The configurations near a small one are small** (`lem:jacobian-factor`). -/
theorem RepArgs.eventually_smallWith {S : SeqDom} {n : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {x : RepArgs N (SequenceAverages.N0 S) j} (hA : ∀ μ y, x.A μ y ∈ G.lieC)
    {α α₁ ε : ℝ} (hε : 0 < ε) (h : SmallWith G S n Q x.U (PairConcrete.aC S • x.A) α α₁) :
    ∀ᶠ z in 𝓝 (x.coords hG), SmallWith G S n Q x.U (PairConcrete.aC S • (x.ofCoords z).A) α (α₁ + ε) := by
  obtain ⟨B, v, h1, h2, h3, h4, h5, h6⟩ := h
  have cA₀ : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => (x.ofCoords z).A μ y := fun μ y =>
    continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply μ).comp continuous_fst))
  have cA : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => (PairConcrete.aC S • (x.ofCoords z).A) μ y := fun μ y =>
    (cA₀ μ y).const_smul (PairConcrete.aC S)
  have eA : (x.ofCoords (x.coords hG)).A = x.A := funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hA μ y)
  have H1 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ μ y, y ∈ Q → y + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖(PairConcrete.aC S • (x.ofCoords z).A) μ y‖ ≤ α₁ + ε :=
    Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun y => Filter.eventually_imp_distrib_left.2 fun hy => Filter.eventually_imp_distrib_left.2 fun hy' => by
      refine (((continuous_const.mul (cA μ y).norm).tendsto (x.coords hG)).eventually_lt_const (u := α₁ + ε) ?_).mono fun z hz => le_of_lt hz
      show (S.L : ℝ) ^ n * ‖(PairConcrete.aC S • (x.ofCoords (x.coords hG)).A) μ y‖ < _
      rw [eA]
      linarith only [(h5 μ y hy hy').2, hε]
  have H2 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ μ μ' ν y, y ∈ Q → y + unit _ μ ∈ Q → y + unit _ ν ∈ Q → y + unit _ μ' ∈ Q → y + unit _ μ' + unit _ ν ∈ Q →
      (S.L : ℝ) ^ n * ‖(PairConcrete.aC S • (x.ofCoords z).A) μ y‖ + ((S.L : ℝ) ^ n) ^ 2 * ‖Ad (x.U μ' y) ((PairConcrete.aC S • (x.ofCoords z).A) ν (y + unit _ μ')) -
        (PairConcrete.aC S • (x.ofCoords z).A) ν y‖ ≤ α₁ + ε :=
    Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun μ' => Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun y =>
      Filter.eventually_imp_distrib_left.2 fun k1 => Filter.eventually_imp_distrib_left.2 fun k2 => Filter.eventually_imp_distrib_left.2 fun k3 =>
      Filter.eventually_imp_distrib_left.2 fun k4 => Filter.eventually_imp_distrib_left.2 fun k5 => by
      have c1 : Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => (S.L : ℝ) ^ n * ‖(PairConcrete.aC S • (x.ofCoords z).A) μ y‖ +
          ((S.L : ℝ) ^ n) ^ 2 * ‖Ad (x.U μ' y) ((PairConcrete.aC S • (x.ofCoords z).A) ν (y + unit _ μ')) - (PairConcrete.aC S • (x.ofCoords z).A) ν y‖ :=
        (continuous_const.mul (cA μ y).norm).add (continuous_const.mul (((continuous_const.mul (cA ν _)).mul continuous_const).sub (cA ν y)).norm)
      refine ((c1.tendsto (x.coords hG)).eventually_lt_const (u := α₁ + ε) ?_).mono fun z hz => le_of_lt hz
      rw [eA]
      linarith only [(h6 μ μ' ν y k1 k2 k3 k4 k5).2, hε]
  filter_upwards [H1, H2] with z k1 k2
  refine ⟨B, v, h1, h2, fun μ y => ?_, h4, fun μ y hy hy' => ⟨(h5 μ y hy hy').1, k1 μ y hy hy'⟩, fun μ μ' ν y a1 a2 a3 a4 a5 => ⟨(h6 μ μ' ν y a1 a2 a3 a4 a5).1, k2 μ μ' ν y a1 a2 a3 a4 a5⟩⟩
  exact (G.lieCSubmodule hG).smul_mem _ (z.1 μ y).2

omit [NeZero N] in
/-- The hypotheses on the potentials hold on every smaller set. -/
theorem IsPot.mono {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {O O' : Set Pr}
    {κ E₀ ε t : ℝ} {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (h : IsPot G Λ Sb O κ E₀ ε t V) (hs : O' ⊆ O) : IsPot G Λ Sb O' κ E₀ ε t V :=
  ⟨fun Y hY l hl => h.meas Y hY l (hs hl), fun Y hY B hB => (h.holo Y hY B hB).mono hs, fun Y hY l hl => h.bd Y hY l (hs hl)⟩

/-! ### The domains of the potentials of the cut walks and of the tail -/

section Walks

variable {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j}

/-- **The outer field stays below a number** near a representative. -/
theorem RepArgs.eventually_outer_le (hg : 0 < g) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b))
    {R : Set (LBond (TT))} {t : ℝ} (ht : ∀ c ∈ R, ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < t) :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ c ∈ R, ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ ≤ t := by
  have hx₀ : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  refine Filter.eventually_all.2 fun c => Filter.eventually_imp_distrib_left.2 fun hc => ?_
  have h1 : ContinuousAt (fun z => ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖) (x.coords hG) :=
    (analyticAt_pi_iff.1 (RepArgs.analyticAt_lif_outerFd A hg (z := x.coords hG) (by rw [hx₀]; exact hsm)) c).continuousAt.norm
  exact (h1.tendsto.eventually_lt_const (by rw [hx₀]; exact ht c hc)).mono fun z hz => le_of_lt hz

theorem RepArgs.isForms_splitArgs (hb : x.IsBase G) (z : RepCoords hG (SequenceAverages.N0 (TT)) j) : ((x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f).IsForms G :=
  ⟨hb.U_mem, fun μ y => (z.1 μ y).2, hb.K_mem, hb.ψ_mem, fun μ y => (z.2.1 μ y).2, hb.skew⟩

variable {Y : Finset A.cubes.Idx} {t : ℝ}

/-- **The domain of the potentials of the tail near a representative.** -/
theorem RepArgs.eventually_tailDom (hg : 0 < g) (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b)) (hadm : ∀ᶠ z in 𝓝 (x.coords hG), A.AdmOn Y (x.ofCoords z).quad)
    (ht : ∀ c : LBond (TT), WalkFamilies.cm c ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y → ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < t) :
    ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f ∈ A.tailDom Y t := by
  filter_upwards [hadm, RepArgs.eventually_outer_le (A := A) (R := {c | WalkFamilies.cm c ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y}) hg hl hh hsm ht] with z h1 h2
  exact ⟨RepArgs.isForms_splitArgs hb z, h1, h2⟩

/-- **The domain of the potentials of the cut walks near a representative**; the outer field lies on the outer bonds. -/
theorem RepArgs.eventually_cutDom (hg : 0 < g) (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b)) (hBo : ∀ b ∈ Bo, ∀ c : LBond (TT), key S n b = c.1 → c ∈ A.outerSet Sb)
    (hadm : ∀ᶠ z in 𝓝 (x.coords hG), A.AdmOn Y (x.ofCoords z).quad)
    (ht : ∀ c : LBond (TT), WalkFamilies.cm c ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y → ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < t) :
    ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f ∈ A.cutDom Sb Y t := by
  filter_upwards [RepArgs.eventually_tailDom hg hb hl hh hsm hadm ht] with z h1
  refine ⟨h1.1, h1.2.1, fun c hc => ?_, h1.2.2⟩
  show A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c = 0
  rcases lif_cases (N := N) A c with ⟨b, hbc, h0⟩ | h0
  · exact (h0 _).trans (ite_eq_right fun hbo => hc (hBo b hbo c hbc))
  · exact h0 _

variable {P : Type*} {p : P} {Ys W : Finset (Site (SequenceAverages.N0 (TT)))} {tt : BdArgs N (SequenceAverages.N0 (TT)) j Ys}

/-- **The set of a part which is read through a splitting.** -/
theorem RepArgs.Represents.mem_split (h : x.Represents G (PairConcrete.aC (TT)) W tt) (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (SplitArgs N (TT))} (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b))
    (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f ∈ 𝒟 f p) :
    tt ∈ sysDat G Ys W (SplitSys A g ϑ Sc Tc Bo i 𝒟) (PairConcrete.aC (TT)) f p := by
  have E1 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b) :=
    Filter.eventually_all.2 fun b => Filter.eventually_imp_distrib_left.2 fun hbo => (hsm b hbo).eventually h.A_mem h.p_mem hh
  exact h.mem_sysDat hr hh (E1.and h𝒟) fun O _ hO => ⟨fun z hz => (hO z hz).1, fun z hz => (hO z hz).2⟩

/-- **The set of the terms of the inner integral**: the hypotheses of `prop:inner-pairs` hold on an open set of parameters `O`, and the potentials are holomorphic with
their bounds, also after the shifts by the mean, on an open set `O₂`. -/
theorem RepArgs.Represents.mem_inner (h : x.Represents G (PairConcrete.aC (TT)) W tt) (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    {X : Finset (scaleGrid S (n + 1)).Idx} {Λ : Finset (scaleGrid S (n + 1)).Idx} {r CA T₂ η κ E₀ ε εV' : ℝ}
    {V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j)} (ht : 0 < t)
    {O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j)} (hzO : x.coords hG ∈ O) (hsm : ∀ z ∈ O, ∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b))
    (hin : A.IsInnerSystem Sb r X O CA t T₂ η x.U (fun z => (x.ofCoords z).quadCoord hG) fun z => A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f))
    (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟 f p) {O₂ : Set (RepCoords hG (SequenceAverages.N0 (TT)) j)} (hO₂ : O₂ ∈ 𝓝 (x.coords hG))
    (hpot : IsPot G Λ Sb O₂ κ E₀ ε (5 / 3 * t) (A.innerV Sb r X x.U (fun z => (x.ofCoords z).quadCoord hG)
      (fun z => A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) fun Y z B => V₀ f p (x.ofCoords z) Y B))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hpot).ShiftBd μ εV') :
    tt ∈ sysDat G Ys W (InnerSys A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟 ht) (PairConcrete.aC (TT)) f p := by
  refine h.mem_sysDat hr hh ((h𝒟.and (hin.isOpen.mem_nhds hzO)).and hO₂) fun O' hO' hs => ?_
  have hpot' := IsPot.mono hpot fun z hz => (hs z hz).2
  exact ⟨fun z hz => (hs z hz).1.1, fun z hz => hsm z (hs z hz).1.2, IsInnerSystem.mono hin hO' fun z hz => (hs z hz).1.2, hpot',
    fun μ h1 h2 Y hY l hl => hsh μ h1 h2 Y hY l (hs l hl).2⟩

/-- **The set of a function of the arguments.** -/
theorem RepArgs.Represents.mem_outer {T : SeqDom} {x : RepArgs N (SequenceAverages.N0 T) j} {Ys W : Finset (Site (SequenceAverages.N0 T))} {tt : BdArgs N (SequenceAverages.N0 T) j Ys}
    (h : x.Represents G (PairConcrete.aC T) W tt) (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) {f : ScaleForms N (SequenceAverages.N0 T)}
    {V₁ : ScaleForms N (SequenceAverages.N0 T) → P → RepArgs N (SequenceAverages.N0 T) j → ℂ} {𝒟 : ScaleForms N (SequenceAverages.N0 T) → P → Set (RepArgs N (SequenceAverages.N0 T) j)} {b : ℝ}
    (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟 f p) (hV : AnalyticAt ℂ (fun z => V₁ f p (x.ofCoords z)) (x.coords hG))
    (hb : ∀ᶠ z in 𝓝 (x.coords hG), ‖V₁ f p (x.ofCoords z)‖ ≤ b) : tt ∈ sysDat G Ys W (OuterSys hG V₁ 𝒟 b) (PairConcrete.aC T) f p :=
  h.mem_sysDat hr hh ((h𝒟.and hV.eventually_analyticAt).and hb) fun _ _ hO => ⟨fun z hz => (hO z hz).1.1, fun z hz => (hO z hz).1.2, fun z hz => (hO z hz).2⟩

end Walks

/-! ### The other parts -/

section Others

variable {P : Type*} {p : P}

/-- **The set of the determinant terms.** -/
theorem RepArgs.Represents.mem_det {Ps : PairTerms.Setting} {Wf : Set (Site (SequenceAverages.N0 Ps.T))} {Ys W : Finset (Site (SequenceAverages.N0 Ps.T))}
    {x : RepArgs N (SequenceAverages.N0 Ps.T) j} {tt : BdArgs N (SequenceAverages.N0 Ps.T) j Ys} (h : x.Represents G (PairConcrete.aC Ps.T) W tt)
    (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) {f : ScaleForms N (SequenceAverages.N0 Ps.T)}
    (hadm : ∀ᶠ z in 𝓝 (x.coords hG), WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) Wf (x.ofCoords z).quad) :
    tt ∈ sysDat G Ys W (detSys hG Wf) (PairConcrete.aC Ps.T) f p := h.mem_sysDat hr hh hadm fun _ _ hO => hO

/-- **The set of the functions of the Jacobian.** -/
theorem RepArgs.Represents.mem_jac {S : SeqDom} {n : ℕ} {Ys W : Finset (Site (SequenceAverages.N0 S))} {x : RepArgs N (SequenceAverages.N0 S) j}
    {tt : BdArgs N (SequenceAverages.N0 S) j Ys} (h : x.Represents G (PairConcrete.aC S) W tt) (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    {f : ScaleForms N (SequenceAverages.N0 S)} {c₀ α α₁ : ℝ} (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hc : α + α₁ < c₀) {y : Site (nn (hS S) S.mT S.k n)}
    {Q : Set (Site (SequenceAverages.N0 S))} (hQ : jacBox S n y ⊆ Q) (hs : SmallWith G S n Q x.U (PairConcrete.aC S • x.A) α α₁) :
    tt ∈ sysDat G Ys W (jacSys hG S n c₀ y) (PairConcrete.aC S) f p := by
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ α + (α₁ + ε) < c₀ := ⟨(c₀ - (α + α₁)) / 2, by linarith only [hc], by linarith only [hc]⟩
  exact h.mem_sysDat hr hh (RepArgs.eventually_smallWith h.A_mem hε hs) fun O _ hO z hz =>
    ⟨Q, x.U, PairConcrete.aC S • (x.ofCoords z).A, α, α₁ + ε, hα, by linarith only [hα₁, hε], hεc, hO z hz, hQ, fun _ _ _ _ => rfl⟩

end Others

end CoreLean.WilsonLoop

end
