module

public import CoreLean.ConjAlgebra
public import CoreLean.WilsonLoop.Core.OpenDomains
public import Mathlib.Analysis.Calculus.FDeriv.Star

@[expose] public section

/-!
# The real part of a family of terms

Core (`BALABAN_CORE.tex`), `lem:step-old-terms` and the proof of `thm:step-density`: the exponent of a density is real because the density is positive. The single
terms which a step forms need not be known to be real for this. With the conjugate pair `q̄ = ((𝐔^*)^{-1}, 𝐉^*)`, which is `q` at the pairs with values in `G` and `𝔤`,
the term `𝐑(X, ·)` is replaced by `𝐑^♯(X, q) = ½(𝐑(X, q) + \overline{𝐑(X, q̄)})`. At the real pairs this is the real part of `𝐑(X, q)`, so that the exponent, if
it is real, is not changed; and the family `𝐑^♯` has all the properties of `def:other-terms`(i) with the same numbers.

* `PairOn.conj`: the conjugate pair; it commutes with the gauge transformations with values in `G`, the isometries, and the restrictions.
* `PairOn.HolomorphicAlong.conj`: `q ↦ \overline{f(q̄)}` is holomorphic along the families if `f` is.
* `RTermFamily.realPart`, `RTermFamily.IsBounded.realPart`, `RTermFamily.realPart_isRealOnReal`, `RTermFamily.HasOpenDomains.realPart`.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {X Y : Finset (Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace PairOn

/-- **The conjugate pair** `q̄ = ((𝐔^*)^{-1}, 𝐉^*)`. -/
def conj (q : PairOn N X) : PairOn N X := ⟨fun b => conjU (q.U b), fun b => (q.J b)ᴴ⟩

theorem conj_conj (q : PairOn N X) : q.conj.conj = q :=
  PairOn.ext (funext fun _ => conjU_conjU _) (funext fun _ => Matrix.conjTranspose_conjTranspose _)

theorem conj_trivial : (trivial : PairOn N X).conj = trivial :=
  PairOn.ext (funext fun _ => conjU_one) (funext fun _ => Matrix.conjTranspose_zero)

theorem conj_restrict (h : Y ⊆ X) (q : PairOn N X) : (q.restrict h).conj = q.conj.restrict h := rfl

/-- The pairs with values in `G` and `𝔤` are their own conjugates. -/
theorem IsReal.conj_eq {q : PairOn N X} (h : q.IsReal G) : q.conj = q :=
  PairOn.ext (funext fun b => conjU_of_unitary (G.unitary _ (h b).1)) (funext fun b => (GaugeGroup.mem_lie_iff.1 (h b).2).2)

theorem MemComplexified.conj {q : PairOn N X} (h : q.MemComplexified G) : q.conj.MemComplexified G :=
  fun b => ⟨conjU_mem_complexified (h b).1, G.conjTranspose_mem_lieC (h b).2⟩

theorem conj_gauge {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) (q : PairOn N X) : (q.gauge u).conj = q.conj.gauge u := by
  have h : ∀ x, conjU (u x) = u x := fun x => conjU_of_unitary (G.unitary _ (hu x))
  refine PairOn.ext (funext fun b => ?_) (funext fun b => ?_)
  · show conjU (u b.1.2 * q.U b * (u (b.1.2 + unit n b.1.1))⁻¹) = u b.1.2 * conjU (q.U b) * (u (b.1.2 + unit n b.1.1))⁻¹
    rw [conjU_mul, conjU_mul, conjU_inv, h, h]
  · show (Ad (u b.1.2) (q.J b))ᴴ = Ad (u b.1.2) (q.J b)ᴴ
    rw [← Ad_conjU, h]

theorem conj_transport (h : LatticeSymm n) (hY : Y = X.image h.site) (q : PairOn N X) : (q.transport h hY).conj = q.conj.transport h hY := by
  refine PairOn.ext (funext fun b => ?_) (funext fun b => ?_)
  · show conjU (if h.sign (h.perm.symm b.1.1) then q.U (preBondIn h hY b) else (q.U (preBondIn h hY b))⁻¹) =
      if h.sign (h.perm.symm b.1.1) then conjU (q.U (preBondIn h hY b)) else (conjU (q.U (preBondIn h hY b)))⁻¹
    split_ifs
    · rfl
    · exact conjU_inv _
  · show (if h.sign (h.perm.symm b.1.1) then q.J (preBondIn h hY b) else -Ad (q.U (preBondIn h hY b))⁻¹ (q.J (preBondIn h hY b)))ᴴ =
      if h.sign (h.perm.symm b.1.1) then (q.J (preBondIn h hY b))ᴴ else -Ad (conjU (q.U (preBondIn h hY b)))⁻¹ (q.J (preBondIn h hY b))ᴴ
    split_ifs
    · rfl
    · rw [Matrix.conjTranspose_neg, ← conjU_inv, Ad_conjU]

theorem conj_translate (t : Site n) (hY : Y = t +ᵥ X) (q : PairOn N X) : (q.translate t hY).conj = q.conj.translate t hY := rfl

theorem EqInner.conj {q q' : PairOn N X} (h : q.EqInner q') : q.conj.EqInner q'.conj :=
  ⟨congrArg (fun U : bondsIn X → GLN => fun b => conjU (U b)) h.1, fun b hb => congrArg Matrix.conjTranspose (h.2 b hb)⟩

theorem coe_conj_U (q : PairOn N X) (b : bondsIn X) : ((q.conj.U b : GLN) : Mat) = Ring.inverse (star (q.U b : Mat)) :=
  (Ring.inverse_unit (star (q.U b))).symm

/-- The conjugation is continuous in the ambient space at the pairs. -/
theorem tendsto_conj (q : PairOn N X) :
    Tendsto (fun a : Ambient N X => ((fun b => Ring.inverse (star (a.1 b)), fun b => star (a.2 b)) : Ambient N X)) (𝓝 q.toAmbient) (𝓝 q.conj.toAmbient) := by
  have h1 : ∀ b, Tendsto (fun a : Ambient N X => Ring.inverse (star (a.1 b))) (𝓝 q.toAmbient) (𝓝 (q.conj.U b : Mat)) := fun b => by
    rw [coe_conj_U]
    have h2 : ContinuousAt Ring.inverse (star (q.U b : Mat)) := NormedRing.inverse_continuousAt (star (q.U b))
    exact h2.tendsto.comp (((continuous_star.comp ((continuous_apply b).comp continuous_fst))).tendsto q.toAmbient)
  exact (tendsto_pi_nhds.2 h1).prodMk_nhds
    (tendsto_pi_nhds.2 fun b => (continuous_star.comp ((continuous_apply b).comp continuous_snd)).tendsto q.toAmbient)

/-- The set of the pairs whose conjugates lie in an open set is open. -/
theorem IsRelOpen.conj {D : Set (PairOn N X)} (hD : IsRelOpen G D) : IsRelOpen G {q | q.conj ∈ D} := by
  intro q hq hqc
  refine ((tendsto_conj q).eventually (hD _ hq hqc.conj)).mono fun a ha q' hq' hqc' => ha q'.conj ?_ hqc'.conj
  rw [← hq']
  exact Prod.ext (funext fun b => coe_conj_U q' b) rfl

theorem IsRelOpen.inter {D D' : Set (PairOn N X)} (hD : IsRelOpen G D) (hD' : IsRelOpen G D') : IsRelOpen G (D ∩ D') := fun q hq hqc =>
  ((hD q hq.1 hqc).and (hD' q hq.2 hqc)).mono fun _ ha q' hq' hqc' => ⟨ha.1 q' hq' hqc', ha.2 q' hq' hqc'⟩

/-- **The conjugate of a function which is holomorphic along the families**, `q ↦ \overline{f(q̄)}`, has this property on the conjugate set. -/
theorem HolomorphicAlong.conj {D : Set (PairOn N X)} {f : PairOn N X → ℂ} (hf : HolomorphicAlong G Set.univ D f) :
    HolomorphicAlong G Set.univ {q | q.conj ∈ D} fun q => star (f q.conj) := by
  intro φ _ hφ hm
  -- the conjugate family on the conjugate polydisc
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PolydiscFamily (PairOn N X), ψ = ⟨φ.dim, star φ.centre, φ.radius, fun v => (φ.toFun (star v)).conj⟩ := ⟨_, rfl⟩
  subst hψ
  have hdom : ∀ {c v : Fin φ.dim → ℂ}, v ∈ polydisc c φ.radius → star v ∈ polydisc (star c) φ.radius := fun {c v} hv =>
    mem_polydisc.2 fun i => by
      have h := mem_polydisc.1 hv i
      rw [Metric.mem_ball, dist_eq_norm] at h ⊢
      rwa [Pi.star_apply, Pi.star_apply, ← star_sub, norm_star]
  have hdom' : ∀ {v : Fin φ.dim → ℂ}, v ∈ polydisc (star φ.centre) φ.radius → star v ∈ φ.domain := fun {v} hv => by
    have h := hdom hv
    rwa [star_star] at h
  have hU : ∀ v ∈ polydisc (star φ.centre) φ.radius, ∀ {f' : (Fin φ.dim → ℂ) → Mat}, DifferentiableOn ℂ f' φ.domain →
      DifferentiableAt ℂ (fun v => star (f' (star v))) v := fun v hv {f'} hf' => by
    have h := ((hf' _ (hdom' hv)).differentiableAt (φ.isOpen_domain.mem_nhds (hdom' hv))).star_star
    rwa [star_star] at h
  have h1 : DifferentiableOn ℂ (toAmbient ∘ fun v => (φ.toFun (star v)).conj) (polydisc (star φ.centre) φ.radius) := by
    have hφ' : DifferentiableOn ℂ (fun v => (φ.toFun v).toAmbient) φ.domain := hφ
    refine DifferentiableOn.prodMk (f₁ := fun v b => ((φ.toFun (star v)).conj.U b : Mat)) (f₂ := fun v b => (φ.toFun (star v)).conj.J b)
      (differentiableOn_pi.2 fun b v hv => ?_) (differentiableOn_pi.2 fun b v hv => ?_)
    · have h2 := hU v hv (f' := fun v => ((φ.toFun v).U b : Mat)) (differentiableOn_pi.1 hφ'.fst b)
      have h3 := (differentiableAt_inverse (𝕜 := ℂ) (star ((φ.toFun (star v)).U b)).isUnit).comp v h2
      exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun v => coe_conj_U _ b)).differentiableWithinAt
    · exact (hU v hv (f' := fun v => (φ.toFun v).J b) (differentiableOn_pi.1 hφ'.snd b)).differentiableWithinAt
  have h2 := hf ⟨φ.dim, star φ.centre, φ.radius, fun v => (φ.toFun (star v)).conj⟩ (Set.mem_univ _) h1 fun v hv =>
    ⟨(hm (hdom' hv)).1, (hm (hdom' hv)).2.conj⟩
  intro v hv
  have h3 := ((h2 _ (hdom hv)).differentiableAt ((isOpen_polydisc _ _).mem_nhds (hdom hv))).star_star
  rw [star_star] at h3
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).differentiableWithinAt
  show star (f (φ.toFun w).conj) = star (f (φ.toFun (star (star w))).conj)
  rw [star_star]

end PairOn

namespace RTermFamily

variable {π ρ : CubeGrid n} (R : RTermFamily N π)

/-- **The real part of a family** `𝐑^♯(X, q) = ½(𝐑(X, q) + \overline{𝐑(X, q̄)})`, at the pairs which lie in the domain with their conjugates. -/
def realPart : RTermFamily N π where
  width := R.width
  domain X := R.domain X ∩ {q | q.conj ∈ R.domain X}
  toFun X q := 1 / 2 * (R X q + star (R X q.conj))

/-- The value at the pairs with values in `G` and `𝔤`. -/
theorem realPart_of_isReal {X : Finset π.Idx} {q : PairOn N (R.sites X)} (h : q.IsReal G) : R.realPart X q = ((R X q).re : ℂ) := by
  show 1 / 2 * (R X q + star (R X q.conj)) = _
  rw [h.conj_eq]
  rw [show R X q + star (R X q) = ((2 * (R X q).re : ℝ) : ℂ) from Complex.add_conj (R X q)]
  push_cast
  ring

theorem mem_realPart_of_isReal {X : Finset π.Idx} {q : PairOn N (R.sites X)} (h : q.IsReal G) : q ∈ R.realPart.domain X ↔ q ∈ R.domain X :=
  ⟨fun hq => hq.1, fun hq => ⟨hq, show q.conj ∈ R.domain X from h.conj_eq.symm ▸ hq⟩⟩

/-- **The family is real at the real pairs.** -/
theorem realPart_isRealOnReal : R.realPart.IsRealOnReal G := fun X q _ h => by
  rw [show R.realPart X q = ((R X q).re : ℂ) from R.realPart_of_isReal h, Complex.ofReal_im]

variable {R}

theorem HasOpenDomains.realPart (h : R.HasOpenDomains (G := G)) : R.realPart.HasOpenDomains (G := G) := fun X hX => (h X hX).inter (h X hX).conj

/-- **The real part of a family has the properties of `def:other-terms`(i)** with the same numbers. -/
theorem IsBounded.realPart {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ} (h : R.IsBounded G 𝔘 ρ ϱ κ) : R.realPart.IsBounded G 𝔘 ρ ϱ κ where
  width_eq := h.width_eq
  domain_subset X hX q hq hJ := h.domain_subset X hX q hq.1 hJ
  gauge_mem X hX q hq w hw := ⟨h.gauge_mem X hX q hq.1 w hw, by
    show (q.gauge w).conj ∈ R.domain X
    rw [PairOn.conj_gauge hw]
    exact h.gauge_mem X hX _ hq.2 w hw⟩
  trivial_mem X hX := ⟨h.trivial_mem X hX, by
    show PairOn.conj PairOn.trivial ∈ R.domain X
    rw [PairOn.conj_trivial]
    exact h.trivial_mem X hX⟩
  holomorphicAlong X hX := by
    intro φ h1 h2 h3
    have a1 := h.holomorphicAlong X hX φ h1 h2 fun v hv => ⟨(h3 hv).1.1, (h3 hv).2⟩
    have a2 := (h.holomorphicAlong X hX).conj φ h1 h2 fun v hv => ⟨(h3 hv).1.2, (h3 hv).2⟩
    exact (a1.add a2).const_mul (1 / 2 : ℂ)
  gauge_invariant := by
    intro X hX (q : PairOn N (R.sites X)) hq hr u hu
    have a := h.gauge_invariant X hX q hq.1 hr u hu
    have hr' : (q.gauge u).conj = (q.conj).gauge u := PairOn.conj_gauge hu q
    exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) a
      ((congrArg (R X) (hr'.trans (congrArg (PairOn.gauge u) hr.conj_eq))).trans (a.trans (congrArg (R X) hr.conj_eq.symm)))
  interior_local := by
    intro X hX (q : PairOn N (R.sites X)) (q' : PairOn N (R.sites X)) he
    obtain ⟨a1, a2⟩ := h.interior_local X hX q q' he
    obtain ⟨b1, b2⟩ := h.interior_local X hX _ _ he.conj
    refine ⟨and_congr a1 b1, ?_⟩
    exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) a2 b2
  norm_le := by
    intro X hX (q : PairOn N (R.sites X)) hq
    have a1 := h.norm_le X hX q hq.1
    have a2 := h.norm_le X hX _ hq.2
    show ‖1 / 2 * (R X q + star (R X q.conj))‖ ≤ _
    have a3 : ‖R X q + star (R X q.conj)‖ ≤ ‖R X q‖ + ‖R X q.conj‖ := (norm_add_le _ _).trans_eq (by rw [norm_star])
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith only [a1, a2, a3]
  translationCovariant := by
    intro X hX hf u hu (q : PairOn N (R.sites X)) hq
    have e : (q.translate (π.centre u) (R.sites_vadd u X)).conj = q.conj.translate (π.centre u) (R.sites_vadd u X) := rfl
    obtain ⟨a1, a2, a3⟩ := h.translationCovariant X hX hf u hu q (hq.imp And.left And.left)
    obtain ⟨b1, b2, b3⟩ := h.translationCovariant X hX hf u hu q.conj (hq.imp And.right And.right)
    refine ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ?_⟩
    show 1 / 2 * (R (u +ᵥ X) (q.translate (π.centre u) (R.sites_vadd u X)) + star (R (u +ᵥ X) (q.conj.translate (π.centre u) (R.sites_vadd u X)))) =
      1 / 2 * (R X q + star (R X q.conj))
    rw [a3, b3]
  isometryCovariant := by
    intro X hX r hs hc hf (q : PairOn N (R.sites X)) hr hq
    have e := PairOn.conj_transport (π.liftSymm r) (R.sites_image r X) q
    have hq' : q.conj ∈ R.domain X ∨ q.conj.transport (π.liftSymm r) (R.sites_image r X) ∈ R.domain (X.image r.site) :=
      hq.imp And.right fun h => e ▸ h.2
    obtain ⟨a1, a2, a3⟩ := h.isometryCovariant X hX r hs hc hf q hr (hq.imp And.left And.left)
    obtain ⟨b1, b2, b3⟩ := h.isometryCovariant X hX r hs hc hf q.conj (hr.conj_eq.symm ▸ hr) hq'
    refine ⟨⟨a1, b1⟩, ⟨a2, (congrArg (· ∈ R.domain (X.image r.site)) e).mpr b2⟩, ?_⟩
    show 1 / 2 * (R (X.image r.site) (q.transport (π.liftSymm r) (R.sites_image r X)) +
      star (R (X.image r.site) (q.transport (π.liftSymm r) (R.sites_image r X)).conj)) = 1 / 2 * (R X q + star (R X q.conj))
    rw [e, a3, b3]

end RTermFamily

end CoreLean.WilsonLoop

end
