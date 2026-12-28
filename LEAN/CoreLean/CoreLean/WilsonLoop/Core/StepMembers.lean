module

public import CoreLean.WilsonLoop.Core.StepInnerMember
public import CoreLean.WilsonLoop.Core.JacobianAtBackground
public import CoreLean.PairTerms5
public import CoreLean.WilsonLoop.Core.ArgPotentials
public import CoreLean.WilsonLoop.Core.StepPartsOuter

@[expose] public section

/-!
# The arguments of a step lie in the sets of the terms of a new boundary term

Core, the proof of `thm:step-density` ("The domains"): by `cor:step-argument-admissible` the quadruples `q_s` of the arguments near a representative are admissible on the sets
whose bonds are interior bonds of the shrunken set (`IsReadable`, `RepArgs.AdmNear`). From this the sets of the walk expansions, of the determinant, and of the functions
`𝗓_c` contain the arguments.

* `RepArgs.AdmNear`: the conclusion of `exists_eventually_admissible`.
* `RepArgs.systemAt_split`, `RepArgs.systemAt_det`, `RepArgs.systemAt_jac`, `RepArgs.Represents.mem_outerSys`.
* `HasPart.of_argPotential`: the value of a potential of the arguments at the inner field `0` as a part of a boundary term.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

/-- **The sets on which the terms of a step read a pair**: they lie in `Y` and their bonds are interior bonds of `Y`. -/
def IsReadable (S : SeqDom) (Y : Set (Tor (ellT S.L S.mT))) (X : Set (Site (SequenceAverages.N0 S))) : Prop :=
  X ⊆ RetainedSmallField.fineSet S Y ∧ ∀ μ y, y ∈ X → y + unit _ μ ∈ X → IsInteriorBond S (RetainedSmallField.fineSet S Y) μ y

theorem IsReadable.mono {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))} {X X' : Set (Site (SequenceAverages.N0 S))} (h : IsReadable S Y X) (hX : X' ⊆ X) : IsReadable S Y X' :=
  ⟨hX.trans h.1, fun μ y h1 h2 => h.2 μ y (hX h1) (hX h2)⟩

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

section Walks

variable {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j} {P : Type*} {p : P} {Ys W : Finset (Site (SequenceAverages.N0 (TT)))}
  {tt : BdArgs N (SequenceAverages.N0 (TT)) j Ys} {Ysh : Set (Tor (ellT S.L S.mT))} {R : ℝ}

variable (A Ysh R) in
/-- **The quadruples `q_s`, `|s| ≤ R`, near a representative are admissible** on every readable set (`cor:step-argument-admissible`, `exists_eventually_admissible`). -/
def RepArgs.AdmNear (x : RepArgs N (SequenceAverages.N0 (TT)) j) : Prop :=
  ∀ᶠ z in 𝓝 (x.coords hG), ∀ s : ℂ, ‖s‖ ≤ R → ∀ X : Set (Site (SequenceAverages.N0 (TT))), IsReadable S Ysh X →
    WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) X (WalkFamilies.pt hG x.U (mixW hG s ((x.ofCoords z).quadCoord hG)))

/-- The quadruples of the arguments near a representative are admissible. -/
theorem RepArgs.AdmNear.quad (h : x.AdmNear A Ysh R) (hle : G.carrier ≤ G.complexified) (hb : x.IsBase G) (hR : 1 ≤ R) :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ X : Set (Site (SequenceAverages.N0 (TT))), IsReadable S Ysh X →
      WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) X (x.ofCoords z).quad := by
  filter_upwards [h] with z hz X hX
  have k := hz 1 (by rwa [norm_one]) X hX
  rwa [mixW_one, show WalkFamilies.pt hG x.U ((x.ofCoords z).quadCoord hG) = (x.ofCoords z).quad from
    RepArgs.pt_quadCoord hG hle (hb.ofCoords z) (RepArgs.lieForms_ofCoords (T := TT) z)] at k

/-- **A representative has a system of a potential which is read through a splitting**, if the splitting stays in the set `𝒟` of the potential near the representative. -/
theorem RepArgs.systemAt_split (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b))
    {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (SplitArgs N (TT))} (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ Sc Tc Bo i f ∈ 𝒟 f p) :
    x.SystemAt (SplitSys A g ϑ Sc Tc Bo i 𝒟) f p := by
  have E1 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b) :=
    Filter.eventually_all.2 fun b => Filter.eventually_imp_distrib_left.2 fun hbo => (hsm b hbo).eventually hl.1 hl.2 hh
  exact RepArgs.systemAt_of_eventually (E1.and h𝒟) fun O _ hO => ⟨fun z hz => (hO z hz).1, fun z hz => (hO z hz).2⟩

end Walks

section Setting

variable {Ps : PairTerms.Setting} {rM CD : ℝ} {F : ActNums} {hj : Ps.n + 1 ≤ Ps.S.k} {P : Type*} {p : P} {Ys W : Finset (Site (SequenceAverages.N0 Ps.T))}
  {x : RepArgs N (SequenceAverages.N0 Ps.T) j} {tt : BdArgs N (SequenceAverages.N0 Ps.T) j Ys} {f : ScaleForms N (SequenceAverages.N0 Ps.T)}

/-- **A representative has a system of a determinant term.** -/
theorem RepArgs.systemAt_det {Ysh : Set (Tor (ellT Ps.S.L Ps.S.mT))}
    (hadm : ∀ᶠ z in 𝓝 (x.coords hG), ∀ X : Set (Site (SequenceAverages.N0 Ps.T)), IsReadable Ps.S Ysh X → WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) X (x.ofCoords z).quad)
    {Wf : Set (Site (SequenceAverages.N0 Ps.T))} (hWf : IsReadable Ps.S Ysh Wf) : x.SystemAt (detSys hG Wf) f p :=
  RepArgs.systemAt_of_eventually hadm fun _ _ hO z hz => hO z hz _ hWf

/-- **A representative has a system of the function `𝗓_c`** (`lem:jacobian-factor`): the cube of the walks at the bond `c` has the small frame on `□̃⁹`. -/
theorem RepArgs.systemAt_jac {Ysh : Set (Tor (ellT Ps.S.L Ps.S.mT))}
    (hadm : ∀ᶠ z in 𝓝 (x.coords hG), ∀ X : Set (Site (SequenceAverages.N0 Ps.T)), IsReadable Ps.S Ysh X → WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) X (x.ofCoords z).quad)
    {c₀ : ℝ} (hc₀ : Ps.cGam ≤ c₀) (hR3 : 3 ≤ Ps.S.R) {Z : Set (Tor (ellT Ps.S.L Ps.S.mT))} (hZ : IsReadable Ps.S Ysh (Xminus Ps.T Z))
    {c : Fin 4 × Site (nn (hS Ps.S) Ps.S.mT Ps.S.k (Ps.n + 1))} (hc : c ∈ cO Ps.S Ps.n)
    (hball : ∀ z, dist z (levelPoint Ps.S (Ps.n + 1) c.2) ≤ gridSide Ps.S (Ps.S.L ^ Ps.S.mM) Ps.n → z ∈ Z) :
    x.SystemAt (jacSys hG Ps.S Ps.n c₀ (RetainedUnit.cm (hS Ps.S) Ps.S.mT Ps.S.k Ps.n c)) f p := by
  obtain ⟨q₀, hq, hqn, hx, hsub⟩ := PairTerms.cube_at_bond hR3 c hc hball
  refine RepArgs.systemAt_of_eventually hadm fun O _ hO z hz => ?_
  have hQ := hO z hz _ hZ q₀ 0 hq (Nat.zero_le _) (by simpa using hsub)
  obtain ⟨α, α₁, hα, hα₁, hlt, U0, B, hUB, hSW⟩ := PairTerms.qsmall_of_Q hQ
  rw [hqn] at hSW
  exact ⟨_, U0, B, α, α₁, hα, hα₁, hlt.trans_le hc₀, hSW, PairTerms.box_sub_enl9 c hc hqn hx, hUB⟩

end Setting

section Value

variable {S : SeqDom} {n : ℕ} {P : Type*} {Ys W : Finset (Site (SequenceAverages.N0 S))} {D An : Finset (Site (SequenceAverages.N0 S))}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {R : Set (Bd S n)} {t b : ℝ}
  {V : ScaleForms N (SequenceAverages.N0 S) → P → RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ}
  {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}

omit [NeZero N] in
theorem zero_mem_smallFd (hG : G.LieInput) (ht : 0 < t) : (0 : Fd N S n) ∈ SmallFd G R t :=
  ⟨fun _ _ => GaugeGroup.mem_lie_iff.2 ⟨(G.lieCSubmodule hG).zero_mem, Matrix.conjTranspose_zero⟩, fun _ _ _ => rfl, fun _ _ => (norm_zero (E := Matrix (Fin N) (Fin N) ℂ)).trans_lt ht⟩

/-- The value of a potential at the inner field `0` is holomorphic near a representative, with its bound. -/
theorem IsArgPotential.value_near {f : ScaleForms N (SequenceAverages.N0 S)} {p : P} {x : RepArgs N (SequenceAverages.N0 S) j}
    (hV : IsArgPotential hG Ys D Rb An f (𝒟 f p) R t (V f p) b) (ht : 0 < t) (hb : x.IsBase G) (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟 f p) :
    AnalyticAt ℂ (fun z => V f p (x.ofCoords z) 0) (x.coords hG) ∧ ∀ᶠ z in 𝓝 (x.coords hG), ‖V f p (x.ofCoords z) 0‖ ≤ b := by
  obtain ⟨O, hO, hOo, hz⟩ := eventually_nhds_iff.1 h𝒟
  exact ⟨hV.holo x O hOo hb hO 0 (zero_mem_smallFd hG ht) _ hz,
    h𝒟.mono fun z hz => hV.norm_le _ hz (hb.ofCoords z) (RepArgs.lieForms_ofCoords z) 0 (zero_mem_smallFd hG ht)⟩

/-- **The arguments lie in the set of the value of a potential at the inner field `0`**, if the potential is defined near a representative. -/
theorem RepArgs.Represents.mem_outerSys {f : ScaleForms N (SequenceAverages.N0 S)} {p : P} {x : RepArgs N (SequenceAverages.N0 S) j} {tt : BdArgs N (SequenceAverages.N0 S) j Ys}
    (h : x.Represents G (PairConcrete.aC S) W tt) (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    (hV : IsArgPotential hG Ys D Rb An f (𝒟 f p) R t (V f p) b) (ht : 0 < t) (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟 f p) :
    tt ∈ sysDat G Ys W (OuterSys hG (fun f p x => V f p x 0) 𝒟 b) (PairConcrete.aC S) f p :=
  h.mem_outer hr hh h𝒟 (hV.value_near ht (h.isBase hr) h𝒟).1 (hV.value_near ht (h.isBase hr) h𝒟).2

/-- **The value of a potential of the arguments at the inner field `0` has a part** (Core, `eq:outer-potentials`): the potential is defined near a representative of every
argument in `𝒜` and near the representatives of the backgrounds. -/
theorem HasPart.of_argPotential (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (ht : 0 < t)
    (hV : ∀ F p, IsArgPotential hG Ys (Ys ∩ W) Rb An F (𝒟 F p) R t (V F p) b) {𝒜 : ScaleForms N (SequenceAverages.N0 S) → P → Set (BdArgs N (SequenceAverages.N0 S) j Ys)}
    (h𝒜 : ∀ F p, ∀ s ∈ 𝒜 F p, ∃ x : RepArgs N (SequenceAverages.N0 S) j, x.Represents G (PairConcrete.aC S) W s ∧ (∀ y, x.r y ∈ G.complexified) ∧
      (∀ i μ y, x.h i μ y ∈ G.lieC) ∧ ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟 F p)
    {Ω : Type*} {F : Ω → ScaleForms N (SequenceAverages.N0 S)} {p : Ω → P} {U : Ω → Config N (SequenceAverages.N0 S)} (hU : ∀ ω μ z, U ω μ z ∈ G.carrier)
    {h : Ω → Fin j → Form1 N (SequenceAverages.N0 S)} (hh : ∀ ω i μ z, h ω i μ z ∈ G.lieC) {free : Prop}
    (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V F p = V F p') {z : Ω → ℂ}
    (h𝒟 : ∀ ω, ∀ᶠ v in 𝓝 ((RepArgs.ofBackground hG (PairConcrete.aC S) (U ω) (h ω)).coords hG),
      (RepArgs.ofBackground hG (PairConcrete.aC S) (U ω) (h ω)).ofCoords v ∈ 𝒟 (F ω) (p ω))
    (hz : ∀ ω, V (F ω) (p ω) (RepArgs.ofBackground hG (PairConcrete.aC S) (U ω) (h ω)) 0 = z ω) :
    HasPart G W Rb An 𝒜 F p (fun ω => (PairOn.ofCurrent (PairConcrete.aC S) hG Ys (U ω), 1, h ω)) free z b := by
  have hb := fun ω => RepArgs.isBase_ofBackground (hG := hG) (a := PairConcrete.aC S) (h := h ω) (hU ω)
  refine HasPart.of_value (V₁ := fun F p x => V F p x 0) (𝒟 := 𝒟) hGc hle ?_ (fun F p s hs => ?_) hU hh (fun hf F p p' => ⟨(hfree hf F p p').1, ?_⟩) h𝒟
    (fun ω => ((hV _ _).value_near ht (hb ω) (h𝒟 ω)).1) (fun ω => ((hV _ _).value_near ht (hb ω) (h𝒟 ω)).2) hz
  · intro F p x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10
    have k := (hV F p).rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 0 (zero_mem_smallFd hG ht)
    rwa [show RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) (0 : Fd N S n) = 0 from funext fun μ => funext fun y => BlockAverageTransports.Ad_zero _] at k
  · obtain ⟨x, hx, hr, hh', hx𝒟⟩ := h𝒜 F p s hs
    exact hx.mem_outerSys hr hh' (hV F p) ht hx𝒟
  · exact funext fun x => congrFun (congrFun (hfree hf F p p').2 x) 0

end Value

end CoreLean.WilsonLoop

end
