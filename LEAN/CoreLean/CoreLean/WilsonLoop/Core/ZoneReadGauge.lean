module

public import CoreLean.WilsonLoop.Core.SecondGaugeReal
public import CoreLean.WilsonLoop.Core.ThirdGluedGauge
public import CoreLean.WilsonLoop.Core.GluedFamily

/-!
# The transformation of the third configuration on the reading set

Core `eq:third-pair`, `prop:third-pair-base`. The analytic transformation
is a product of the actual transformations of the two charts. Only the
bound for the base uses a logarithm of this product.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {P : ZoneSetup D G} {F : ℂ → Values N C.size}
  {k u : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The transformation of `eq:third-pair`, extended by the identity. -/
def readingGauge (P : ZoneSetup D G) (B : Values N C.size)
    (k u g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Site C.size) :=
  if x ∈ P.X then P.joinedGauge B k u g x else 1

omit [NeZero N] in
theorem zoneReadOutside {x : Site C.size} (hx : x ∈ P.X) (hi : x ∉ P.I) :
    x ∈ P.O := by
  have hz : P.θ x = 0 := Classical.byContradiction fun h ↦ hi
    (P.nearI x hx h (Finset.mem_inter.2 ⟨subset_siteNbhd _ _ (Finset.mem_singleton_self x), hx⟩))
  exact P.nearO x hx (by rw [hz]; norm_num) (Finset.mem_inter.2 ⟨subset_siteNbhd _ _ (Finset.mem_singleton_self x), hx⟩)

omit [NeZero N] in
/-- The joining gauge is analytic on the segment and real near zero. -/
theorem zoneReadGauge
    (hi : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Inputs (F (y * Complex.I)))
    (ha : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.AnalyticInputs F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, P.RealInputs (F x))
    (hk : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x,
      AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hu : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ P.O,
      AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hkr : ∀ᶠ a : ℝ in 𝓝 0, ∀ x, k a x ∈ G.carrier)
    (hur : ∀ᶠ a : ℝ in 𝓝 0, ∀ x ∈ P.O, u a x ∈ G.carrier)
    (hg : ∀ x, g x ∈ G.carrier) :
    let t := fun z ↦ P.readingGauge (F z) (k z) (u z) g
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x, AnalyticAt ℂ
      (fun z ↦ (t z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    ∀ᶠ a : ℝ in 𝓝 0, ∀ x, t a x ∈ G.carrier := by
  intro t
  constructor
  · intro y hy x
    by_cases hx : x ∈ P.X
    · by_cases hxI : x ∈ P.I
      · simp only [t,readingGauge,ite_eq_left hx,joinedGauge,ite_eq_left hxI]
        exact (hk y hy x).val_units_inv
      have ht : AnalyticAt ℂ (fun z ↦ (zoneTransition (P.exponentForm (F z)) x :
          Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) :=
        analyticAt_expU ((hi y hy).analyticAt_exponentForm (V := F) (ha y hy).v x) Complex.I
      simp only [t,readingGauge,ite_eq_left hx,joinedGauge,ite_eq_right hxI,Units.val_mul]
      exact (ht.fun_mul analyticAt_const).fun_mul
        (hu y hy x (zoneReadOutside hx hxI)).val_units_inv
    simp only [t,readingGauge,ite_eq_right hx]
    exact analyticAt_const
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hi0 : P.Inputs (F 0) := by simpa only [Complex.ofReal_zero,zero_mul] using hi 0 h0
  have ha0 : P.AnalyticInputs F 0 := by simpa only [Complex.ofReal_zero,zero_mul] using ha 0 h0
  have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝 0) (𝓝 0) :=
    Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have close : ∀ᶠ z : ℂ in 𝓝 0, ∀ y ∈ P.E,
      ‖((F z).v y : Matrix (Fin N) (Fin N) ℂ) - 1‖ < P.r :=
    (eventually_all_finset _).2 fun y hy ↦
      ((ha0.v y hy).continuousAt.sub continuousAt_const).norm.eventually_lt_const (hi0.close y hy).2
  filter_upwards [hr,hkr,hur,hlim.eventually close] with a ha' hka hua hc
  intro x
  by_cases hx : x ∈ P.X
  · simp only [t,readingGauge,ite_eq_left hx,joinedGauge]
    split_ifs with hxI
    · exact inv_mem (hka x)
    have hl : P.exponentForm (F a) x ∈ G.lie := by
      apply G.smul_mem_lie
      by_cases he : x ∈ P.E
      · rw [zoneLog, ite_eq_left he]
        exact (P.chart.2 _ (P.complex (ha'.v x he)) (hc x he)).2 (ha'.v x he)
      rw [zoneLog,ite_eq_right he]
      exact G.zero_mem_lie
    exact mul_mem (mul_mem (GaugeGroup.expU_I_smul_mem hl) (hg x))
      (inv_mem (hua x (zoneReadOutside hx hxI)))
  rw [show t a x = 1 from ite_eq_right hx]
  exact G.carrier.one_mem

/-- The radius for the gauge factor in a minimiser base. It uses the
size of the inner gauge and the size of the outer gauge relative to
its value at zero. -/
theorem exists_zoneReadGaugeLog (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq C.toScales C.eM he R} {P : ZoneSetup D G} {B : Values N C.size}
      {k u g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a η : ℝ},
      P.Inputs B → 0 ≤ P.c₀ → P.c₀ ≤ 1 →
      2 * (2 * P.c₀ + a) ≤ c → 4 * (2 * P.c₀ + a) ≤ η →
      (∀ x ∈ P.I, k x ∈ G.complexified ∧ ‖(k x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      (∀ x ∈ P.O, ∃ p ∈ G.complexified,
        ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧ u x = p * g x) →
      ∀ x ∈ P.X, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧
        P.readingGauge B k u g x = expU (Complex.I • l) := by
  let H := G.exists_expU_mul_of_near
  let c := Classical.choose H
  refine ⟨c,(Classical.choose_spec H).1,?_⟩
  intro C he R _ D P B k u g a η h hc₀ hc₁ hsmall hη hk hu x hx
  have localLog : ∀ {w g q : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b : ℝ},
      w ∈ G.complexified → g ∈ G.complexified → q ∈ G.carrier →
      ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a → ‖(g : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ b →
      2 * (a + b) ≤ c → ∃ l ∈ G.lieC, ‖l‖ ≤ 4 * (a + b) ∧
        w * q * g⁻¹ = expU (Complex.I • l) * q := (Classical.choose_spec H).2
  have log {w p : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : w ∈ G.complexified)
      (hp : p ∈ G.complexified) (hw' : ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * P.c₀)
      (hp' : ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) :
      ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ w * p⁻¹ = expU (Complex.I • l) := by
    obtain ⟨l,hl,hl',eq⟩ : ∃ l ∈ G.lieC, ‖l‖ ≤ 4 * (2 * P.c₀ + a) ∧
        w * 1 * p⁻¹ = expU (Complex.I • l) * 1 :=
      localLog (w := w) (g := p) (q := 1) (a := 2 * P.c₀)
        (b := a) hw hp G.carrier.one_mem hw' hp' hsmall
    exact ⟨l,hl,hl'.trans hη,by simpa only [mul_one] using eq⟩
  rw [readingGauge, ite_eq_left hx, joinedGauge]
  split_ifs with hxI
  · simpa only [one_mul] using log (w := 1) (p := k x) G.complexified.one_mem
      (hk x hxI).1 (by simp [hc₀]) (hk x hxI).2
  obtain ⟨p,hp,hp',eq⟩ : ∃ p ∈ G.complexified,
      ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a ∧ u x = p * g x :=
    hu x (zoneReadOutside hx hxI)
  rw [eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  have hl : ‖P.exponentForm B x‖ ≤ P.c₀ := by
    rw [exponentForm,hmul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (P.gaugeCut.mem_Icc x).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (P.gaugeCut.mem_Icc x).2).trans ?_
    by_cases hxE : x ∈ P.E
    · exact h.bounds.norm_le x hxE
    rw [zoneLog,ite_eq_right hxE,norm_zero]
    exact hc₀
  exact log (h.transition_mem x) hp ((norm_expU_I_smul_sub_one_le_two_mul (hl.trans hc₁)).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num))) hp'

end CoreLean.WilsonLoop.ZoneSetup
