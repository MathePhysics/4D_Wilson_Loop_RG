module

public import CoreLean.WilsonLoop.Core.OpenArgs
public import CoreLean.WilsonLoop.Core.BoundaryMoveHolo
public import CoreLean.WilsonLoop.Core.BoundaryMembership

@[expose] public section

/-!
# What the functions of the boundary terms use, near given data

The function `Φ_𝐁` over data `e` is defined at the forms with numbers less than `t_*` if the moved arguments lie in the domain of the term there (`MoveBase.IsRead`). The
domain is open relative to the admissible rotations and boundary fields, and the forms with numbers at most `t' < t_*` form a compact set. Hence the function over all data
near `e` is defined at the forms with numbers less than `t'`.

* `isCompact_stepForms`: the set of the forms.
* `MoveBase.triple_complexified`: the moved arguments have values in `G^c` and `𝔤^c`.
* `MoveBase.eventually_isRead`: the statement on the data near `e`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator Topology
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {j n : ℕ} {h₀ : ℕ} {c C α : ℝ}

/-- **The forms of a step**: with values in `𝔤^c`, zero off the bonds of two sets, and with numbers at most `b` and `b'` on these sets. They form a compact set. -/
theorem isCompact_stepForms (hG : G.LieInput) (Z Zs : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (β b b' : ℝ) :
    IsCompact {H : Form1 N (SequenceAverages.N0 S) | (∀ ν x, H ν x ∈ G.lieC) ∧ (∀ ν x, (ν, x) ∉ bondsSet S Z ∪ bondsSet S Zs → H ν x = 0) ∧
      FieldBounds S Z n V β b H ∧ FieldBounds S Zs n V β b' H} := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hev : ∀ ν x, Continuous fun H : Form1 N (SequenceAverages.N0 S) => H ν x := fun ν x => (continuous_apply x).comp (continuous_apply ν)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have a1 : IsClosed {H : Form1 N (SequenceAverages.N0 S) | ∀ ν x, H ν x ∈ G.lieC} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun ν => isClosed_iInter fun x => (isClosed_lieC hG).preimage (hev ν x)
    have a2 : IsClosed {H : Form1 N (SequenceAverages.N0 S) | ∀ ν x, (ν, x) ∉ bondsSet S Z ∪ bondsSet S Zs → H ν x = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun ν => isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_singleton.preimage (hev ν x)
    exact a1.inter (a2.inter ((isClosed_fieldBounds Z n V β b).inter (isClosed_fieldBounds Zs n V β b')))
  · refine (isBounded_iff_forall_norm_le).2 ⟨(|b| + |b'|) / sp S.L S.k n, fun H ⟨_, h2, h3, h4⟩ => ?_⟩
    have hR : 0 ≤ (|b| + |b'|) / sp S.L S.k n := by positivity
    refine (pi_norm_le_iff_of_nonneg hR).2 fun ν => (pi_norm_le_iff_of_nonneg hR).2 fun x => ?_
    by_cases hx : (ν, x) ∈ bondsSet S Z ∪ bondsSet S Zs
    swap
    · rw [h2 ν x hx, norm_zero]; exact hR
    rw [le_div_iff₀ hsp, mul_comm]
    rcases hx with hx | hx
    · exact ((mul_le_mul_of_nonneg_left (norm_le_sup1On S H hx) hsp.le).trans h3.sup).trans ((le_abs_self b).trans (le_add_of_nonneg_right (abs_nonneg b')))
    · exact ((mul_le_mul_of_nonneg_left (norm_le_sup1On S H hx) hsp.le).trans h4.sup).trans ((le_abs_self b').trans (le_add_of_nonneg_left (abs_nonneg b)))

variable {W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))} {Y : Finset (Site (SequenceAverages.N0 (oldSeq S n)))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))} {𝔅 : Set (BPt (oldSeq S n))}

/-- **The moved arguments have values in `G^c` and `𝔤^c`.** -/
theorem MoveBase.triple_complexified (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    {e : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j} {H : Form1 N (SequenceAverages.N0 (oldSeq S n))} (hs : SmallMove G (oldSeq S n) c e.U e.A (moveForm hG (oldSeq S n) W H) α 𝔅)
    (hY : ∀ x ∈ Y, x ∈ blockSet (oldSeq S n) 𝔅) (hD : ∀ ν x, e.D ν x ∈ G.lieC) (hr : ∀ x, e.r x ∈ G.complexified) (hh : ∀ i μ x, e.h i μ x ∈ G.lieC)
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) e.U α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
      ‖e.h i μ x‖ ≤ 1 / 16) : BdArgs.Complexified G (e.triple (S := oldSeq S n) hG W Y Sb H) := by
  have hexp : ∀ (M : Form1 N (SequenceAverages.N0 S)), (∀ ν x, M ν x ∈ G.lieC) → ∀ ν x, expU (Complex.I • (aC (oldSeq S n) • M) ν x) ∈ G.complexified :=
    fun M hM ν x => expU_mem_complexified hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hM ν x))
  have hmem : ∀ ν x, moveC (moveC e.U (aC (oldSeq S n) • e.A)) (aC (oldSeq S n) • moveForm hG (oldSeq S n) W H) ν x ∈ G.complexified := fun ν x =>
    G.complexified.mul_mem (hexp _ (fun ν x => (hs.mem ν x).2) ν x) (G.complexified.mul_mem (hexp _ (fun ν x => (hs.mem ν x).1) ν x) (hle (hs.gauge ν x)))
  refine ⟨fun b => ⟨hmem _ _, (G.lieCSubmodule hG).add_mem (current_mem_lieC (aC (oldSeq S n)) hG hmem _ _) (hD _ _)⟩,
    fun x => G.complexified.mul_mem (G.complexified.inv_mem (moveGauge_mem_complexified K hSq hs hY x)) (hr x), fun i μ x => ?_⟩
  change moveField (oldSeq S n) e.U e.A (moveForm hG (oldSeq S n) W H) Sb e.h i μ x ∈ G.lieC
  unfold moveField
  by_cases hm : (μ, x) ∈ Sb (i + 1)
  · simp only [hm, ite_true]
    obtain ⟨⟨p₁, p₂, hB⟩, h1⟩ := hb i μ x hm
    exact (K.field (oldSeq S n) hSq e.U e.A _ α 𝔅 hs i p₁ p₂ μ _ hB c K.c_pos.le le_rfl (fun ρ z hz hz' =>
      (hB.scaled_le hz (hs.size ρ z (hB.subset hz) (hB.subset hz')).2).1) _ (hh i μ x) h1).2.1
  · simp only [hm, ite_false]
    exact hh i μ x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U₀ : Config N (SequenceAverages.N0 S)} {A D : E → Form1 N (SequenceAverages.N0 S)} {r : E → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h : E → Fin j → Form1 N (SequenceAverages.N0 S)}
  {P : Type*} {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {B : BoundaryFamily N π j P} {geo : BoundaryGeometry π}
  {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))} {X : Finset π.Idx}

/-- **What the function `Φ_𝐁` uses holds near given data**: the forms `A`, `D`, the rotation, and the boundary field are holomorphic functions of a parameter near `z₀`; at
`z₀` the function is defined at the forms with numbers less than `t_*`, and the bounds of `A` and of the boundary field are strict; the domain of the term is open relative to
a set `Cs` of arguments, which contains the moved arguments for all parameters near `z₀` (`hC`). Then for all parameters near `z₀` the function is defined at the forms with
numbers less than `t' < t_*`. -/
theorem MoveBase.eventually_isRead (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} {p : P} {Ao : Finset (Site (SequenceAverages.N0 (oldSeq S n)))}
    {ad : Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {β ts ε : ℝ}
    (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) (hε : 0 ≤ ε) (hW : W ⊆ bondsSet S Z) {z₀ : E} (hA : AnalyticAt ℂ A z₀) (hD : AnalyticAt ℂ D z₀)
    (hr : ∀ x, AnalyticAt ℂ (fun z => (r z x : Matrix (Fin N) (Fin N) ℂ)) z₀) (hh : ∀ i, AnalyticAt ℂ (fun z => h z i) z₀)
    (he : (⟨U₀, A z₀, D z₀, r z₀, h z₀⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).IsRead hG c α 𝔅 B geo Sd X F p W Ao ad Z Zs V β ts ε)
    (hAs : ∀ μ x, x ∈ blockSet (oldSeq S n) 𝔅 → x + unit _ μ ∈ blockSet (oldSeq S n) 𝔅 → vectorBlockSpacing (oldSeq S n) x * ‖A z₀ μ x‖ < c)
    (hhs : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → ‖h z₀ i μ x‖ < 1 / 16)
    (hmem : ∀ᶠ z in 𝓝 z₀, (∀ ν x, A z ν x ∈ G.lieC) ∧ (∀ ν x, D z ν x ∈ G.lieC) ∧ (∀ x, r z x ∈ G.complexified) ∧ ∀ i μ x, h z i μ x ∈ G.lieC)
    {Cs : Set (BdArgs N (SequenceAverages.N0 (oldSeq S n)) j (B.support X))} (hO : BdArgs.IsRelOpen G Cs (B.domain X F p))
    (hC : ∀ᶠ z in 𝓝 z₀, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * ε) H →
      SmallMove G (oldSeq S n) c U₀ (A z) (cutForm W H) α 𝔅 → ∀ T : BdArgs N (SequenceAverages.N0 (oldSeq S n)) j (B.support X),
        T = (⟨U₀, A z, D z, r z, h z⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H →
          T ∈ Cs ∧ ∀ r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y ∈ Ao, r' y = T.2.1 y) → r' ∈ ad)
    {ts' : ℝ} (hts : ts' < ts) :
    ∀ᶠ z in 𝓝 z₀, (⟨U₀, A z, D z, r z, h z⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).IsRead hG c α 𝔅 B geo Sd X F p W Ao ad Z Zs V β ts' ε := by
  -- the bounds of `A` and `h` near `z₀`
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ μ x, x ∈ blockSet (oldSeq S n) 𝔅 → x + unit _ μ ∈ blockSet (oldSeq S n) 𝔅 → vectorBlockSpacing (oldSeq S n) x * ‖A z μ x‖ ≤ c := by
    refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => Filter.eventually_imp_distrib_left.2 fun k1 => Filter.eventually_imp_distrib_left.2 fun k2 => ?_
    have k3 : ContinuousAt (fun z => vectorBlockSpacing (oldSeq S n) x * ‖A z μ x‖) z₀ :=
      continuousAt_const.mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA μ) x).continuousAt.norm
    exact (k3.eventually_lt continuousAt_const (hAs μ x k1 k2)).mono fun z hz => hz.le
  have h2 : ∀ᶠ z in 𝓝 z₀, ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sd (B.support X) (i + 1) → ‖h z i μ x‖ ≤ 1 / 16 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => Filter.eventually_imp_distrib_left.2 fun k1 => ?_
    have k3 : ContinuousAt (fun z => ‖h z i μ x‖) z₀ := (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hh i) μ) x).continuousAt.norm
    exact (k3.eventually_lt continuousAt_const (hhs i μ x k1)).mono fun z hz => hz.le
  -- the moved arguments lie in the domain, by the compactness of the set of the forms
  have h3 := (isCompact_stepForms (n := n) hG Z Zs V β ts' (ts' * ε)).eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z H => ∀ T : BdArgs N (SequenceAverages.N0 (oldSeq S n)) j (B.support X),
      T = (⟨U₀, A z, D z, r z, h z⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H →
        T.Complexified G → T ∈ Cs → T ∈ B.domain X F p) fun H ⟨k1, _, k3, k4⟩ => by
      obtain ⟨m1, m2, -⟩ := he.dom H k1 ts' hts k3 k4
      rw [← moveForm_of_mem (hG := hG) (S := oldSeq S n) (W := W) k1] at m1
      have m3 := hmem.self_of_nhds
      have m4 := MoveBase.triple_complexified (e := ⟨U₀, A z₀, D z₀, r z₀, h z₀⟩) K hSq hG hle m1 he.support m3.2.1 m3.2.2.1 m3.2.2.2 fun i μ x hx =>
        ⟨(he.field i μ x hx).1, (he.field i μ x hx).2.2⟩
      have m5 := (analyticAt_boundaryTriple_family (S := oldSeq S n) (q₀ := (z₀, H)) K hSq hG hA hD hr hh m1 (B.support X) he.support he.field).continuousAt
      refine (m5.eventually (hO _ m2 m4)).mono fun q hq T hT hTc hTC => hq T ?_ hTc hTC
      rw [hT]
      rfl
  filter_upwards [h1, h2, h3, hmem, hC] with z k1 k2 k3 ⟨k4, k5, k6, k7⟩ k8
  refine ⟨he.support, k5, k6, fun i μ x hx => ⟨(he.field i μ x hx).1, k7 i μ x, k2 i μ x hx⟩, he.bonds, fun H hH t ht f1 f2 => ?_⟩
  obtain ⟨m1, -, -⟩ := he.dom H hH t (ht.trans hts) f1 f2
  have m2 : SmallMove G (oldSeq S n) c U₀ (A z) (cutForm W H) α 𝔅 :=
    ⟨m1.nonneg, m1.le, m1.gauge, m1.chart, fun μ x => ⟨k4 μ x, (m1.mem μ x).2⟩, fun μ x hx hx' => ⟨k1 μ x hx hx', (m1.size μ x hx hx').2⟩⟩
  obtain ⟨T, hT⟩ : ∃ T : BdArgs N (SequenceAverages.N0 (oldSeq S n)) j (B.support X),
    T = (⟨U₀, A z, D z, r z, h z⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H := ⟨_, rfl⟩
  obtain ⟨m3, m4⟩ := k8 H hH t (ht.trans hts) f1 f2 m2 T hT
  -- the form may be cut to the bonds of the two sets
  obtain ⟨H₁, hH₁⟩ : ∃ H₁, H₁ = cutForm (bondsSet S Z ∪ bondsSet S Zs) H := ⟨_, rfl⟩
  have n1 : ∀ ν x, H₁ ν x ∈ G.lieC := fun ν x => by rw [hH₁]; exact cutForm_mem hG hH ν x
  have n2 : ∀ ν x, (ν, x) ∈ bondsSet S Z ∪ bondsSet S Zs → H ν x = H₁ ν x := fun ν x hx => by rw [hH₁]; exact (ite_eq_left hx).symm
  have n3 : moveForm hG (oldSeq S n) W H₁ = moveForm hG (oldSeq S n) W H := by
    rw [moveForm_of_mem (S := oldSeq S n) n1, moveForm_of_mem (S := oldSeq S n) hH]
    funext ν x
    by_cases hx : (ν, x) ∈ W
    · simp only [cutForm, hx, ite_true]; exact (n2 ν x (Or.inl (hW hx))).symm
    · simp only [cutForm, hx, ite_false]
  have n4 : H₁ ∈ {H : Form1 N (SequenceAverages.N0 S) | (∀ ν x, H ν x ∈ G.lieC) ∧ (∀ ν x, (ν, x) ∉ bondsSet S Z ∪ bondsSet S Zs → H ν x = 0) ∧
      FieldBounds S Z n V β ts' H ∧ FieldBounds S Zs n V β (ts' * ε) H} := by
    refine ⟨n1, fun ν x hx => by rw [hH₁]; exact ite_eq_right hx, (f1.congr hbig fun μ x hx => n2 μ x (Or.inl hx)).mono_h ht.le, ?_⟩
    exact (f2.congr hbig fun μ x hx => n2 μ x (Or.inr hx)).mono_h (mul_le_mul_of_nonneg_right ht.le hε)
  have n5 : T = (⟨U₀, A z, D z, r z, h z⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).triple (S := oldSeq S n) hG W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) H₁ := by
    rw [hT]
    unfold MoveBase.triple boundaryTriple
    rw [n3]
  have n6 : T.Complexified G := by
    rw [hT]
    exact MoveBase.triple_complexified (e := ⟨U₀, A z, D z, r z, h z⟩) K hSq hG hle (by rw [moveForm_of_mem (S := oldSeq S n) hH]; exact m2) he.support k5 k6 k7 fun i μ x hx =>
      ⟨(he.field i μ x hx).1, k2 i μ x hx⟩
  have n7 := k3 H₁ n4 T n5 n6 m3
  rw [hT] at n7 m4
  exact ⟨m2, n7, m4⟩

end CoreLean.WilsonLoop

end
