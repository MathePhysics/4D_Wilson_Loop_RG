module

public import CoreLean.WilsonLoop.Core.ReadRegular
public import CoreLean.WilsonLoop.Core.StepAction

@[expose] public section

/-!
# The Second Family of Regular Terms as a Part of a Boundary Term

The terms of the second family are holomorphic along the families of pairs over one gauge field (Core, `def:derived-terms`(i)). The arguments of a boundary term
do not contain this gauge field. The bounds of the class are not strict, so it is not open. At the pairs which lie in the class with a neighbourhood, over one gauge field, the terms are
holomorphic along all families: near a parameter the pairs of a family lie in the class over this gauge field.

## Main Statements

* `innerPairs`: the pairs which lie in a class with a neighbourhood.
* `RegularFamily.IsRegularAlong.isReadRegular`: **a family which is regular along a class has the properties which a boundary term reads**, on these pairs.
* `RegularFamily.IsReadRegular.add`: the sum of two such families has them, on the intersection of the sets.
-/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {π c : CubeGrid n}

/-- **The pairs which lie in the class with a neighbourhood**, among the pairs with values in `G^c` and `𝔤^c`, over one gauge field. -/
def innerPairs (G : GaugeGroup N) (𝔒 : PairSetsOver N π) : PairSets N π := fun X => {q | ∃ U, (q, U) ∈ 𝔒 X ∧
  ∀ᶠ a in 𝓝 q.toAmbient, ∀ q' : PairOn N (π.unionSites X), q'.toAmbient = a → q'.MemComplexified G → (q', U) ∈ 𝔒 X}

theorem innerPairs_subset (𝔒 : PairSetsOver N π) (X : Finset π.Idx) : innerPairs G 𝔒 X ⊆ overPairs 𝔒 X := fun _ ⟨U, hU, _⟩ => ⟨U, hU⟩

/-- **A family which is regular along a class has the properties which a boundary term reads**, on the pairs which lie in the class with a neighbourhood. -/
theorem RegularFamily.IsRegularAlong.isReadRegular {E : RegularFamily N π c} {𝔒 : PairSetsOver N π} {E₀ κ : ℝ} (hE : E.IsRegularAlong G 𝔒 E₀ κ)
    (hg : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ overPairs 𝔒 X, ∀ w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → q.gauge w ∈ overPairs 𝔒 X) :
    E.IsReadRegular G (innerPairs G 𝔒) E₀ κ where
  holo X hX z hz φ _ hφ hm z₀ hz₀ := by
    obtain ⟨⟨U, -, hO⟩, -⟩ := hm hz₀
    have h1 : ContinuousAt (fun z => (φ.toFun z).toAmbient) z₀ := (hφ.differentiableAt (φ.isOpen_domain.mem_nhds hz₀)).continuousAt
    have h2 : ∀ᶠ z in 𝓝 z₀, z ∈ φ.domain ∧ (φ.toFun z, U) ∈ 𝔒 X := by
      filter_upwards [h1.eventually hO, φ.isOpen_domain.mem_nhds hz₀] with z h3 h4
      exact ⟨h4, h3 _ rfl (hm h4).2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h2
    have hs : polydisc z₀ (fun _ => δ) ⊆ Metric.ball z₀ δ := fun z hz => (dist_pi_lt_iff hδ).2 fun i => Metric.mem_ball.1 (hz i (mem_univ i))
    have h5 := hE.holomorphicAlong X hX z hz U ⟨φ.dim, z₀, fun _ => δ, φ.toFun⟩ (mem_univ _) (hφ.mono fun z hz => (hball z (hs hz)).1)
      fun z hz => ⟨(hball z (hs hz)).2, (hm (hball z (hs hz)).1).2⟩
    exact ((h5 z₀ fun i _ => Metric.mem_ball_self hδ).differentiableAt ((isOpen_polydisc _ _).mem_nhds fun i _ => Metric.mem_ball_self hδ)).differentiableWithinAt
  reads X hX z hz q hq₁ hr w hw q' hq₁' h := by
    have hq := innerPairs_subset 𝔒 X hq₁
    have hq' := innerPairs_subset 𝔒 X hq₁'
    have e1 := hE.interior_local X hX z hz q' hq' _ (hg X hX q hq w hw) h
    exact e1.trans (hE.gauge_invariant X hX z hz q hq hr w hw (hg X hX q hq w hw))
  norm_le X hX z hz q hq := hE.norm_le X hX z hz q (innerPairs_subset 𝔒 X hq)

/-- The sum of two families. -/
theorem RegularFamily.IsReadRegular.add {E E' : RegularFamily N π c} {𝔘 𝔘' : PairSets N π} {E₀ E₀' κ : ℝ} (h : E.IsReadRegular G 𝔘 E₀ κ)
    (h' : E'.IsReadRegular G 𝔘' E₀' κ) : (E + E').IsReadRegular G (fun X =>
        𝔘 X ∩ 𝔘' X) (E₀ + E₀') κ where
  holo X hX z hz φ hφ' hφ hm := (h.holo X hX z hz φ hφ' hφ fun _ hz => ⟨(hm hz).1.1, (hm hz).2⟩).add (h'.holo X hX z hz φ hφ' hφ fun _ hz => ⟨(hm hz).1.2, (hm hz).2⟩)
  reads X hX z hz q hq hr w hw q' hq' he := congrArg₂ (· + ·) (h.reads X hX z hz q hq.1 hr w hw q' hq'.1 he) (h'.reads X hX z hz q hq.2 hr w hw q' hq'.2 he)
  norm_le X hX z hz q hq := (norm_add_le _ _).trans ((add_le_add (h.norm_le X hX z hz q hq.1) (h'.norm_le X hX z hz q hq.2)).trans_eq (add_mul _ _ _).symm)

/-- The properties on smaller sets. -/
theorem RegularFamily.IsReadRegular.mono_set {E : RegularFamily N π c} {𝔘 𝔘' : PairSets N π} {E₀ κ : ℝ} (h : E.IsReadRegular G 𝔘 E₀ κ) (hs : ∀ X, 𝔘' X ⊆ 𝔘 X) :
    E.IsReadRegular G 𝔘' E₀ κ where
  holo X hX z hz φ hφ' hφ hm := h.holo X hX z hz φ hφ' hφ fun _ hz => ⟨hs X (hm hz).1, (hm hz).2⟩
  reads X hX z hz q hq hr w hw q' hq' he := h.reads X hX z hz q (hs X hq) hr w hw q' (hs X hq') he
  norm_le X hX z hz q hq := h.norm_le X hX z hz q (hs X hq)

end CoreLean.WilsonLoop

end
