module

public import CoreLean.WilsonLoop.Core.ReadInner
public import CoreLean.WilsonLoop.Core.ReadWeights

@[expose] public section

/-!
# The outer potentials as parts of a boundary term

Core, the proof of `thm:step-density`: the numbers `v'(Y)`, which are the potentials of the localised action and of the further part of the exponent at the outer field, for the
domains `Y` outside the inner region, and the potentials `𝐍^t(Y)` of the tail of the outer field.

* `ActStep.isSplitPotential_tailOuter`: the potentials of the tail are read through a splitting.
* `OuterSys`, `isReadPart_ofValue`: a function of the arguments which is holomorphic, bounded, and invariant (`ValInvariant`) is a part;
  `PotInvariant.value`: this holds for the potentials of the inner integral at the inner field `0`.
* `isReadPart_outerTerm`: the sum over the domains `Y` with `Y' = X`.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps WalkFamilies
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {r : ℝ}

namespace WalkFamilies.ActStep

variable {Y : Finset A.cubes.Idx}

variable (Y) in
/-- **The domain of the potentials of the tail**: the pair is admissible on `Y`, and the outer field is at most `t` there. -/
def tailDom (t : ℝ) : Set (SplitArgs N (TT)) :=
  {y | y.IsForms G ∧ A.AdmOn Y y.quad ∧ ∀ c : LBond (TT), WalkFamilies.cm c ∈ cubeSet A.cubes Y → ‖y.φ c‖ ≤ t}

/-- The bound `eq:tail-outer-bound`. -/
def tailBound (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (r κ κ₀ t d : ℝ) : ℝ :=
  2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (2 ^ (6 * 2 ^ 10) + 1) ^ 2 *
    ((countND F.RW * F.meanC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 2) * Real.exp (45 * (κ + 1 + κ₀)) * t) *
      (countND F.RW * F.gammaTailC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1 + κ₀)) *
        Real.exp (-(F.δI / 16 * (r - 2 * diamC (TT) F.RW))) * t)) * Real.exp (3 * (κ + 1)) * Real.exp (-(κ * d))

/-- **The potentials of the tail of the outer field are read through a splitting.** -/
theorem isSplitPotential_tailOuter (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hle : G.carrier ≤ G.complexified) {κ κ₀ : ℝ}
    (hκ : 0 ≤ κ) (hκ₀ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀) (hκM : 2 ^ 17 * (3 * (κ + 1 + κ₀)) ≤ F.δI * (S.L : ℝ) ^ S.mM) {t : ℝ} (ht : 0 ≤ t) :
    IsSplitPotential G (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) (A.tailDom Y t) (fun y => A.tailOuterPot Sb r Y y.quad y.φ) (A.tailBound r κ κ₀ t (A.cubes.linSize Y)) := by
  refine ⟨fun {Pr _ _ O} hO y hy hm l₀ hl₀ => ?_, fun y hy y' hy' u hu hr => ?_, fun y hy => A.norm_tailOuterPot_le hγr hSb hκ hκ₀ hκM hy.2.1 ht hy.2.2⟩
  · obtain ⟨w, hw, he⟩ := hy.exists_quadCoord hG hle hO (fun l hl => (hm l hl).1) hl₀
    have h3 : ∀ᶠ l in 𝓝 l₀, A.AdmOn Y (WalkFamilies.pt hG (y l₀).U (w l)) := by
      filter_upwards [he, hO.mem_nhds hl₀] with l h4 h5
      rw [h4]; exact (hm l h5).2.1
    refine (A.tailOuterPot_analytic (Sb := Sb) (r := r) hγr hSb hw (hy.φ l₀ hl₀) h3).congr ?_
    filter_upwards [he] with l h4
    rw [h4]
  · have hΦu : A.AdmOn Y (y.quad.gauge u) := admissible_QGamXT_gauge hG hle hu hy.2.1
    have hO := hy.1.vOk hG hle
    have h1 : A.SameOn (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) (y.quad.gauge u) y'.quad := by
      refine ⟨⟨fun μ x => G.complexified.mul_mem (G.complexified.mul_mem (hle (hu _)) (hO.1 μ x)) (G.complexified.inv_mem (hle (hu _))), fun μ ν x => ?_⟩, hy'.1.vOk hG hle, hΦu.mono Set.inter_subset_left,
        hy'.2.1.mono Set.inter_subset_left,
        hr.U, fun μ x hx => ?_⟩
      · show Ad (u x) _ = -Ad (u x) _
        rw [hO.2 μ ν x, Ad_neg]
      · rw [SplitArgs.quad_J, J_gauge]
        exact (hr.J μ x hx).trans (congrArg (Ad (u x)) (y.quad_J μ x).symm)
    refine (SameOn.tailOuterPot A hRX hγr hSb h1 (f := fun c => Ad (u (WalkFamilies.cm c)) (y.φ c)) hr.φ).trans ?_
    exact A.tailOuterPot_gauge hγr hSb hy.2.1 u (fun x => hle (hu x)) hΦu

end WalkFamilies.ActStep

namespace WilsonLoop

variable {T : SeqDom} {j : ℕ} {P : Type*}

variable (hG) in
/-- **The systems of a function of the arguments**: an open set of parameters at which the arguments are in the domain and the function is holomorphic with its bound. -/
structure OuterSys (V₁ : ScaleForms N (SequenceAverages.N0 T) → P → RepArgs N (SequenceAverages.N0 T) j → ℂ) (𝒟 : ScaleForms N (SequenceAverages.N0 T) → P → Set (RepArgs N (SequenceAverages.N0 T) j)) (b : ℝ)
    (f : ScaleForms N (SequenceAverages.N0 T)) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 T) j) (O : Set (RepCoords hG (SequenceAverages.N0 T) j)) : Prop where
  read : ∀ z ∈ O, x₀.ofCoords z ∈ 𝒟 f p
  holo : AnalyticOnNhd ℂ (fun z => V₁ f p (x₀.ofCoords z)) O
  bd : ∀ z ∈ O, ‖V₁ f p (x₀.ofCoords z)‖ ≤ b

variable {V₁ : ScaleForms N (SequenceAverages.N0 T) → P → RepArgs N (SequenceAverages.N0 T) j → ℂ} {𝒟 : ScaleForms N (SequenceAverages.N0 T) → P → Set (RepArgs N (SequenceAverages.N0 T) j)} {b : ℝ}

/-- The value of a function of the arguments in a system. -/
def outerSysE (f : ScaleForms N (SequenceAverages.N0 T)) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 T) j) (O : Set (RepCoords hG (SequenceAverages.N0 T) j)) (_ : OuterSys hG V₁ 𝒟 b f p x₀ O) (z : RepCoords hG (SequenceAverages.N0 T) j) : ℂ :=
  V₁ f p (x₀.ofCoords z)

variable (G) in
/-- **A function of the arguments takes the same value at two representatives of related pairs**, in the sense of `PotInvariant`. -/
def ValInvariant (a : ℂ) (Y D : Finset (Site (SequenceAverages.N0 T))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 T))) (An : Finset (Site (SequenceAverages.N0 T))) (V₁ : ScaleForms N (SequenceAverages.N0 T) → P → RepArgs N (SequenceAverages.N0 T) j → ℂ)
    (𝒟 : ScaleForms N (SequenceAverages.N0 T) → P → Set (RepArgs N (SequenceAverages.N0 T) j)) : Prop :=
  ∀ f p, ∀ x ∈ 𝒟 f p, ∀ x' ∈ 𝒟 f p, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
    ∀ u s : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
      (u = 1 ∨ x.RealPair G a Y D Rb ∧ ∀ i μ y, f i μ y ∈ G.lie) →
        (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (f i μ y) = f i μ y) → (∀ y ∈ An, s y = 1) → x.Rel a Y D Rb u s x' → V₁ f p x' = V₁ f p x

/-- **A holomorphic and invariant function of the arguments is a part of a boundary term.** -/
theorem isReadPart_ofValue (hGc : IsClosed G.mats) {a : ℂ} (ha : a ≠ 0) {Y W : Finset (Site (SequenceAverages.N0 T))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 T))} {An : Finset (Site (SequenceAverages.N0 T))}
    (hV : ValInvariant G a Y (Y ∩ W) Rb An V₁ 𝒟) :
    IsReadPart (Y := Y) (P := P) G W Rb An (sysDat G Y W (OuterSys hG V₁ 𝒟 b) a) (sysPart G Y W (OuterSys hG V₁ 𝒟 b) a outerSysE) b ∧
      HasSystemValues G Y W (OuterSys hG V₁ 𝒟 b) a outerSysE :=
  isReadPart_ofSystems hGc ha (fun _ _ _ _ h _ _ => h.holo)
    (fun f p _ _ h _ _ h' _ _ hb hb' z hz z' hz' u s hu hs hr hF hs1 hrel => hV f p _ (h.read z hz) _ (h'.read z' hz') (hb.ofCoords z) (hb'.ofCoords z')
      (RepArgs.lieForms_ofCoords z) (RepArgs.lieForms_ofCoords z') u s hu hs hr hF hs1 hrel)
    fun _ _ _ _ h _ _ z hz => h.bd z hz

/-- **The potentials of the inner integral at the inner field `0`** are invariant functions of the arguments. -/
theorem PotInvariant.value {Y D : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))} {An : Finset (Site (SequenceAverages.N0 (TT)))}
    {X : Finset (scaleGrid S (n + 1)).Idx} {t : ℝ} (ht : 0 < t) {V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j)} (h : PotInvariant G hj hmw hC Y D Rb An Sb X t V₀ 𝒟)
    {Y' : Finset (scaleGrid S n).Idx} (hY' : (scaleGrid S n).Conn Y') (hX : coarseSet S hj Y' ⊆ X) :
    ValInvariant G (PairConcrete.aC (TT)) Y D Rb An (fun f p x => V₀ f p x Y' 0) 𝒟 := fun f p x hx x' hx' hb hb' hl hl' u s hu hs hr hF hs1 hrel => by
  have h0 : (0 : Fd N S n) ∈ SmallFd G (S₀ S n Sb Y') (5 / 3 * t) := ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun _ _ => (norm_zero (E := Mat)).trans_lt (by positivity)⟩
  have h1 : RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) (0 : Fd N S n) = 0 := funext fun μ => funext fun y => BlockAverageTransports.Ad_zero _
  exact (congrArg (V₀ f p x' Y') h1.symm).trans (h f p x hx x' hx' hb hb' hl hl' u s hu hs hr hF hs1 hrel Y' hY' hX 0 h0)

/-- **The outer terms are parts of a boundary term**: the sum over the domains `Y` with `Y' = X`. -/
theorem isReadPart_outerTerm (hGc : IsClosed G.mats) {a : ℂ} (ha : a ≠ 0) {ι : Type*} (s : Finset ι) {V₁ : ι → ScaleForms N (SequenceAverages.N0 T) → P → RepArgs N (SequenceAverages.N0 T) j → ℂ}
    {𝒟 : ι → ScaleForms N (SequenceAverages.N0 T) → P → Set (RepArgs N (SequenceAverages.N0 T) j)} {b : ι → ℝ} {Y W : Finset (Site (SequenceAverages.N0 T))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 T))} {An : Finset (Site (SequenceAverages.N0 T))}
    (hV : ∀ i ∈ s, ValInvariant G a Y (Y ∩ W) Rb An (V₁ i) (𝒟 i)) :
    IsReadPart (Y := Y) (P := P) G W Rb An (fun f p => {t | ∀ i ∈ s, t ∈ sysDat G Y W (OuterSys hG (V₁ i) (𝒟 i) (b i)) a f p})
      (fun f p t => ∑ i ∈ s, sysPart G Y W (OuterSys hG (V₁ i) (𝒟 i) (b i)) a outerSysE f p t) (∑ i ∈ s, b i) :=
  IsReadPart.sum s fun i hi => (isReadPart_ofValue hGc ha (hV i hi)).1

end WilsonLoop

end CoreLean

end
