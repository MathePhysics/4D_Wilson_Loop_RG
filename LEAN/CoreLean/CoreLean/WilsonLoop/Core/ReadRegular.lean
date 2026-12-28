module

public import CoreLean.WilsonLoop.Core.ReadPart

@[expose] public section

/-!
# The regular terms as a part of a boundary term

Core, `eq:new-boundary-term`: the new boundary terms contain the sums of the regular terms `𝐄(X, q, z)` over the points `z` of `X ∩ Λ_i`.

* `RegularFamily.ReadsInner`: the terms take the same value at a pair and at every pair which agrees with a gauge transform of it, in the second entry at the interior
  bonds only.
* `RegularFamily.IsReadRegular`: the properties of a family of regular terms which a boundary term reads; they hold for the families which are regular on the spaces
  of pairs (`RegularFamily.IsRegular.isReadRegular`), and for those which are regular along the families over one gauge field on open sets.
* `IsReadPart.regular`: the sums over a set of points of the domain are a part.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*} {Y W : Finset (Site n)}

/-- **The regular terms are read at the interior bonds and are invariant** (Core, `def:regular-terms`(ii), (vii)): the values at a pair `q` of `𝔘 X` and at a pair of
`𝔘 X` which agrees with `q^w`, `w` with values in `G`, on the bonds of `X`, in the second entry at the interior bonds, are equal. -/
def RegularFamily.ReadsInner {π c : CubeGrid n} (E : RegularFamily N π c) (G : GaugeGroup N) (𝔘 : PairSets N π) : Prop :=
  ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X, ∀ w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
    ∀ q' ∈ 𝔘 X, q'.EqInner (q.gauge w) → E X q' z = E X q z

/-- **The properties of a family of regular terms which a boundary term reads**, on the sets `𝔘 X` of pairs: the terms are holomorphic along the families of the set, take
the same value at a real pair and at every pair which agrees with a gauge transform of it, in the second entry at the interior bonds, and have the bound `E₀ e^{-κ d_j(X)}`. -/
structure RegularFamily.IsReadRegular {π c : CubeGrid n} (E : RegularFamily N π c) (G : GaugeGroup N) (𝔘 : PairSets N π) (E₀ κ : ℝ) : Prop where
  holo : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), PairOn.HolomorphicAlong G Set.univ (𝔘 X) fun q ↦ E X q z
  reads : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X, q.IsReal G → ∀ w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
    ∀ q' ∈ 𝔘 X, q'.EqInner (q.gauge w) → E X q' z = E X q z
  norm_le : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X, ‖E X q z‖ ≤ E₀ * Real.exp (-κ * π.linSize X)

theorem RegularFamily.IsRegular.isReadRegular {π c : CubeGrid n} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ)
    (hI : E.ReadsInner G 𝔘) : E.IsReadRegular G 𝔘 E₀ κ where
  holo X hX z hz := (hE.holomorphicNear X hX z hz).holomorphicOn.holomorphicAlong (𝒜 := Set.univ)
  reads X hX z hz q hq _ := hI X hX z hz q hq
  norm_le := hE.norm_le

/-- **The sums of the regular terms of a domain in `Y ∩ W`** over a set of its points, as a part. -/
theorem IsReadPart.regular {π c : CubeGrid n} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ : ℝ} (hE : E.IsReadRegular G 𝔘 E₀ κ)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hY : π.unionSites X ⊆ Y) (hW : π.unionSites X ⊆ W) (s : Finset c.Idx) (hs : s ⊆ c.pointsIn (π.unionSites X))
    (Rb : Fin j → Set (Fin 4 × Site n)) (A : Finset (Site n)) :
    IsReadPart (P := P) G W Rb A (fun _ _ => {t : BdArgs N n j Y | t.1.restrict hY ∈ 𝔘 X}) (fun _ _ t => ∑ z ∈ s, E X (t.1.restrict hY) z)
      (#s * (E₀ * Real.exp (-κ * π.linSize X))) where
  holo F p φ _ hφ hm := by
    refine DifferentiableOn.fun_sum fun z hz => ?_
    refine (hE.holo X hX z (hs hz)) ⟨φ.dim, φ.centre, φ.radius, fun z => (φ.toFun z).1.restrict hY⟩
      (Set.mem_univ _) ?_ fun z hz => ⟨(hm hz).1, (hm hz).2.1.restrict hY⟩
    have h1 : DifferentiableOn ℂ (fun z => (φ.toFun z).embed) φ.domain := hφ
    exact (differentiableOn_pi.2 fun b : bondsIn (π.unionSites X) => differentiableOn_pi.1 h1.fst.fst ⟨b.1, bondsIn_mono hY b.2⟩).prodMk
      (differentiableOn_pi.2 fun b : bondsIn (π.unionSites X) => differentiableOn_pi.1 h1.fst.snd ⟨b.1, bondsIn_mono hY b.2⟩)
  gauge F p _ t ht hr u hu t' ht' ha := by
    have hYW : π.unionSites X ⊆ Y ∩ W := subset_inter hY hW
    have e : (t'.1.restrict hY).EqInner ((t.1.restrict hY).gauge u) := by
      refine ⟨funext fun b => (ha.U ⟨b.1, bondsIn_mono hY b.2⟩ (bondsIn_mono hYW b.2)).symm, fun b hb =>
        (ha.J ⟨b.1, bondsIn_mono hY b.2⟩ (bondsIn_mono hYW b.2) (mem_innerBondsIn.2 fun ν hν => ?_)).symm⟩
      have h1 := mem_innerBondsIn.1 hb ν hν
      exact ⟨h1.1.trans hYW, h1.2.trans hYW⟩
    exact sum_congr rfl fun z hz => hE.reads X hX z (hs hz) _ ht (fun b => hr.1 _) u hu _ ht' e
  rotated _ _ _ _ _ _ _ _ _ _ _ := rfl
  norm_le F p t ht := (norm_sum_le _ _).trans ((sum_le_sum fun z hz => hE.norm_le X hX z (hs hz) _ ht).trans_eq (by rw [sum_const, nsmul_eq_mul]))

end CoreLean.WilsonLoop

end
