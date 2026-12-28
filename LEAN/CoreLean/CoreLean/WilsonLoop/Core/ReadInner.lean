module

public import CoreLean.WilsonLoop.Core.RepQuadruple

@[expose] public section

/-!
# The terms of the inner integral as a part of a boundary term

Core, the proof of `thm:step-density`: the function `𝖤^ã(X; q, σ(g, h))` of `prop:inner-pairs` at the quadruple of a representative and at the outer field
`σ(g, h)` of the rotation and the boundary field, for potentials `𝐕°` which are functions of the arguments.

* `RepArgs.outerFd`: the outer field on the bonds of the scale `n`.
* `innerSys`: the systems, an open set of parameters on which `prop:inner-pairs` applies; `innerSysE`: the values.
* `isReadPart_inner`: they are a part.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies
  WalkFamilies.ActStep

variable {N j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

section Outer

variable (hG hmw hC) (g ϑ : ℝ) (Sc Tc Bo : Set (Bd S n)) (i : Fin j) (f : ScaleForms N (SequenceAverages.N0 (TT)))

/-- The record of a bond of the scale `n` on the fine lattice. -/
def fineRec (b : Bd S n) : Fin 4 × Site (SequenceAverages.N0 (TT)) := (b.1, SFCov.ups (hS S) S.mT S.k n b.2)

/-- **The outer field `σ(r, h)`** as a function on the bonds of the scale `n`: at the outer bonds `Bo` the field of the rotation and the boundary field. -/
def _root_.CoreLean.WilsonLoop.RepArgs.outerFd (x : RepArgs N (SequenceAverages.N0 (TT)) j) : Fd N S n := fun μ y =>
  if (μ, y) ∈ Bo then x.outerAt hG g ϑ Sc Tc i f (μ, y) (fineRec hmw hC (μ, y)) else 0

end Outer

/-- The first end of a bond of the layers which is the bond `b` of the scale `n`. -/
theorem cm_of_key {b : Bd S n} {c : LBond (TT)} (hj : n + 1 ≤ S.k) (hc : key S n b = c.1) : cm c = SFCov.ups (hS S) S.mT S.k n b.2 := by
  show BlockFormDirichlet.LayerBump.initialFine (TT) c = _
  rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) hc).symm,
    ← show levelPoint S n b.2 = c.1.2.1 from congrArg (fun p => p.2.1) hc]
  exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)

section Rel

variable {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j} {f : ScaleForms N (SequenceAverages.N0 (TT))} {x x' : RepArgs N (SequenceAverages.N0 (TT)) j}
  {Y D : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))}
  {u s : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The outer field is transformed by `Ad_u`** on every set of sites on which the pairs are related. -/
theorem lif_outerFd_of_rel (h : x.Rel (PairConcrete.aC (TT)) Y D Rb u s x') (hs : ∀ y, s y ∈ G.carrier) (hF : ∀ b ∈ Bo, f (i + 1) b.1 (fineRec hmw hC b).2 ∈ G.lie)
    (hsF : ∀ μ, ∀ y ∈ Y, Ad (s y) (f (i + 1) μ y) = f (i + 1) μ y) {D' : Set (Site (SequenceAverages.N0 (TT)))} (hY : ∀ y ∈ D', y ∈ Y)
    (hR : ∀ b ∈ Bo, b ∈ Sc → (fineRec hmw hC b).2 ∈ D' → fineRec hmw hC b ∈ Rb i) {c : LBond (TT)} (hc : cm c ∈ D') :
    A.lif (x'.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c = Ad (u (cm c)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c) := by
  by_cases hk : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hb⟩ := hk
    have h1 := cm_of_key hj hb
    rw [A.lif_of_key _ hb, A.lif_of_key _ hb]
    by_cases hbo : b ∈ Bo
    · have hy : (fineRec hmw hC b).2 ∈ D' := by
        show SFCov.ups (hS S) S.mT S.k n b.2 ∈ D'
        exact h1 ▸ hc
      have e1 : ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.outerFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 = x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) :=
        fun x => ite_eq_left hbo
      rw [e1, e1, h1]
      exact h.outerAt (hs _) (hF b hbo) (hsF b.1 _ (hY _ hy)) (hY _ hy) fun hSc => hR b hbo hSc hy
    · have e1 : ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.outerFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 = 0 := fun x => ite_eq_right hbo
      rw [e1, e1]
      exact (map_zero (RelativeAverage.AdL _)).symm
  · have h0 : ∀ B' : Fd N S n, A.lif B' c = 0 := fun B' => Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hk ⟨b, hb⟩
    rw [h0, h0]
    exact (map_zero (RelativeAverage.AdL _)).symm

end Rel

section System

variable {P : Type*} {Λ : Finset (scaleGrid S (n + 1)).Idx} (Sb : Set (Bd S n)) (g ϑ : ℝ) (Sc Tc Bo : Set (Bd S n)) (i : Fin j) (X : Finset (scaleGrid S (n + 1)).Idx)
  (r CA t T₂ η κ E₀ ε εV' : ℝ) (Λ)
  (V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ)
  (𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j))

/-- **The systems of the terms of the inner integral**: an open set of parameters on which the quadruples and the outer fields satisfy the hypotheses of
`prop:inner-pairs` for the polymer `X`, and the potentials, which are formed at the arguments of the sets `𝒟 f p`, are holomorphic with their bounds, also after the
shifts by the mean. -/
structure InnerSys (ht : 0 < t) (f : ScaleForms N (SequenceAverages.N0 (TT))) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 (TT)) j)
    (O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j)) : Prop where
  read : ∀ z ∈ O, x₀.ofCoords z ∈ 𝒟 f p
  small : ∀ z ∈ O, ∀ b ∈ Bo, (x₀.ofCoords z).SmallAt hG g i f (fineRec hmw hC b)
  inner : A.IsInnerSystem Sb r X O CA t T₂ η x₀.U (fun z => (x₀.ofCoords z).quadCoord hG)
    fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)
  pot : IsPot G Λ Sb O κ E₀ ε (5 / 3 * t) (A.innerV Sb r X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG)
    (fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) fun Y z B => V₀ f p (x₀.ofCoords z) Y B)
  shift : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht pot).ShiftBd μ εV'

variable {A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟}

/-- **The value `𝖤^ã(X; q, σ(r, h))`** in a system. -/
def innerSysE (ht : 0 < t) (f : ScaleForms N (SequenceAverages.N0 (TT))) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 (TT)) j)
    (O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j)) (h : InnerSys A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟 ht f p x₀ O)
    (z : RepCoords hG (SequenceAverages.N0 (TT)) j) : ℂ :=
  A.innerE Sb r X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) ht h.pot z X

variable (G hj hmw hC) in
/-- **The potentials correspond at two representatives of related pairs**: for a gauge transformation `u` with values in `G`, at real arguments unless `u = 1`, and a change
`s` of the rotation which keeps the fluctuation fields and is `1` at the sites of `An`. -/
def PotInvariant (Y D : Finset (Site (SequenceAverages.N0 (TT)))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT))))
    (An : Finset (Site (SequenceAverages.N0 (TT)))) (Sb : Set (Bd S n)) (X : Finset (scaleGrid S (n + 1)).Idx) (t : ℝ)
    (V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ)
    (𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j)) : Prop :=
  ∀ f p, ∀ x ∈ 𝒟 f p, ∀ x' ∈ 𝒟 f p, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
    ∀ u s : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
      (u = 1 ∨ x.RealPair G (PairConcrete.aC (TT)) Y D Rb ∧ ∀ i μ y, f i μ y ∈ G.lie) →
        (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (f i μ y) = f i μ y) → (∀ y ∈ An, s y = 1) →
          x.Rel (PairConcrete.aC (TT)) Y D Rb u s x' → ∀ Y', (scaleGrid S n).Conn Y' → coarseSet S hj Y' ⊆ X → ∀ B ∈ SmallFd G (S₀ S n Sb Y') (5 / 3 * t),
            V₀ f p x' Y' (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = V₀ f p x Y' B

/-- **The terms of the inner integral are a part of a boundary term** (`prop:inner-pairs`): with the bound of `prop:mean-integral`(iii). -/
theorem isReadPart_inner (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) {cA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (ht : 0 < t) (hη : 0 ≤ η)
    (hcond : ActCond F S cA CA κ εV' (4 / 3 * t)) (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)))
    {Y W : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))}
    {An : Finset (Site (SequenceAverages.N0 (TT)))} (hD : ∀ y ∈ A.nearX Sb r X ∩ walkZone A.hD F.RW, y ∈ Y ∩ W)
    (hR : ∀ b ∈ Bo, b ∈ Sc → (fineRec hmw hC b).2 ∈ A.nearX Sb r X ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb i) (hV : PotInvariant G hj hmw hC Y (Y ∩ W) Rb An Sb X t V₀ 𝒟) :
    IsReadPart (Y := Y) (P := P) G W Rb An
      (sysDat G Y W (InnerSys A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟 ht) (PairConcrete.aC (TT)))
      (sysPart G Y W (InnerSys A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟 ht) (PairConcrete.aC (TT)) (innerSysE ht))
      (2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
        Real.exp (-(23 / 20 * κ * (scaleGrid S (n + 1)).d X ∅))) ∧
      HasSystemValues G Y W (InnerSys A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟 ht) (PairConcrete.aC (TT)) (innerSysE ht) := by
  refine isReadPart_ofSystems hGc (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos _).ne')
    (fun f p x₀ O h hO h₀ => (h.inner.innerE_holo hγr hSb hc ht hη h.pot hcond h.shift hθ hκ₂ hε).1) ?_
    fun f p x₀ O h hO h₀ z hz => (h.inner.innerE_holo hγr hSb hc ht hη h.pot hcond h.shift hθ hκ₂ hε).2 z hz
  intro f p x O h x' O' h' hO hO' hb hb' z hz z' hz' u s hu hs hr hF hs1 hrel
  have hl := RepArgs.lieForms_ofCoords (x₀ := x) z
  have hl' := RepArgs.lieForms_ofCoords (x₀ := x') z'
  have e : CoreLean.WalkFamilies.pt hG x.U ((x.ofCoords z).quadCoord hG) = (x.ofCoords z).quad := RepArgs.pt_quadCoord hG hle (hb.ofCoords z) hl
  have e' : CoreLean.WalkFamilies.pt hG x'.U ((x'.ofCoords z').quadCoord hG) = (x'.ofCoords z').quad := RepArgs.pt_quadCoord hG hle (hb'.ofCoords z') hl'
  have hY : ∀ y ∈ A.nearX Sb r X ∩ walkZone A.hD F.RW, y ∈ Y := fun y hy => (Finset.mem_inter.1 (hD y hy)).1
  have hO₁ := RepArgs.vOk_quad hG hle (hb'.ofCoords z') hl'
  have hO₂ := RepArgs.vOk_quad hG hle (hb.ofCoords z) hl
  refine innerE_pair hRX hγr hSb hle hCA h'.inner h.inner subset_rfl subset_rfl ht h'.pot h.pot hu hz' hz (e' ▸ hO₁) ?_ ?_ ?_ (fun c hc => ?_) fun Y' hY' hYX B hB => ?_
  · rw [e]
    exact ⟨fun μ y => G.complexified.mul_mem (G.complexified.mul_mem (hle (hu _)) (hO₂.1 μ y)) (G.complexified.inv_mem (hle (hu _))), fun μ ν y => by
      show Ad (u y) _ = -Ad (u y) _
      rw [hO₂.2 μ ν y, Ad_neg]⟩
  · intro μ y h1 h2
    rw [e, e']
    exact hrel.quad_U (hD y h1) (hD _ h2)
  · rw [e, e']
    exact hrel.quad_J hD
  · exact lif_outerFd_of_rel A hrel hs (fun b hbo => (h.small z hz b hbo).F_mem) (hF (i + 1) (Nat.succ_le_succ (Nat.zero_le _)) i.2) hY hR hc
  · exact hV f p _ (h.read z hz) _ (h'.read z' hz') (hb.ofCoords z) (hb'.ofCoords z') hl hl' u s hu hs hr hF hs1 hrel Y' hY'.1 hYX B hB

end System

end CoreLean.WilsonLoop

end
