module

public import CoreLean.WilsonLoop.Core.PairConj
public import CoreLean.WilsonLoop.Core.RegularSumCovariant
public import CoreLean.WilsonLoop.Core.StepAction

@[expose] public section

/-!
# The real part of a family of regular terms

Core, the proof of `thm:step-density`: the exponent of a density is real because the density is positive, and the single terms which a step forms need not be known to be real for this. With the conjugate
pair `q̄` (`PairOn.conj`) the term `𝐄(X, ·, z)` is replaced by `½(𝐄(X, q, z) + \overline{𝐄(X, q̄, z)})`, as for the `𝐑`-terms (`RTermFamily.realPart`). At the real pairs this is the real part.

* `PairOn.HolomorphicNear.conj`: `q ↦ \overline{f(q̄)}` is holomorphic near the conjugate set.
* `RegularFamily.realPart`, `realPart_of_isReal`, `realPart_isRealOnReal`.
* `RegularFamily.IsRegular.realPart`, `RegularFamily.SumCovariant.realPart`: the properties of `def:regular-terms` with the same numbers.
-/

open Set Filter

open scoped Matrix Matrix.Norms.L2Operator Topology Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace PairOn

variable {X : Finset (Site n)}

/-- The conjugation of the ambient space of the pairs. -/
def conjAmbient (a : Ambient N X) : Ambient N X := (fun b => Ring.inverse (star (a.1 b)), fun b => star (a.2 b))

theorem conjAmbient_toAmbient (q : PairOn N X) : conjAmbient q.toAmbient = q.conj.toAmbient :=
  Prod.ext (funext fun b => (coe_conj_U q b).symm) rfl

/-- **The conjugate of a function which is holomorphic near a set** is holomorphic near the conjugate set. -/
theorem HolomorphicNear.conj {D D' : Set (PairOn N X)} {f : PairOn N X → ℂ} (hf : HolomorphicNear G D f) (hD : ∀ q ∈ D', q.conj ∈ D) :
    HolomorphicNear G D' fun q => star (f q.conj) := by
  obtain ⟨O, hO, hDO, h⟩ := hf
  refine ⟨interior (conjAmbient ⁻¹' O), isOpen_interior, ?_, fun q hq hqO => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (tendsto_conj q (hO.mem_nhds (hDO ⟨_, hD q hq, rfl⟩)))
  · have h0 : q.toAmbient ∈ conjAmbient ⁻¹' O := interior_subset hqO
    have h1 : q.conj.toAmbient ∈ O := conjAmbient_toAmbient q ▸ (h0 : conjAmbient q.toAmbient ∈ O)
    obtain ⟨V, hV, H, hH, he⟩ := h q.conj hq.conj h1
    -- the neighbourhood of the pairs with invertible bond variables whose conjugates lie in `V`
    have hu : {a : Ambient N X | ∀ b, IsUnit (a.1 b)} ∈ 𝓝 q.toAmbient :=
      Filter.eventually_all.2 fun b => ((continuous_apply b).comp continuous_fst).continuousAt.eventually (Units.isOpen.mem_nhds (q.U b).isUnit)
    refine ⟨{a | ∀ b, IsUnit (a.1 b)} ∩ conjAmbient ⁻¹' interior V, inter_mem hu (tendsto_conj q (interior_mem_nhds.2 hV)), fun a => star (H (conjAmbient a)), ?_, ?_⟩
    · intro a ha
      have h2 : DifferentiableAt ℂ (fun a : Ambient N X => H (fun b => Ring.inverse (a.1 b), a.2)) (star a) := by
        have h3 : DifferentiableAt ℂ (fun a : Ambient N X => ((fun b => Ring.inverse (a.1 b), a.2) : Ambient N X)) (star a) := by
          refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun b => ?_) differentiableAt_snd
          have h5 : DifferentiableAt ℂ (fun a : Ambient N X => a.1 b) (star a) :=
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : bondsIn X => Mat) b).comp (ContinuousLinearMap.fst ℂ (bondsIn X → Mat) (bondsIn X → Mat))).differentiableAt
          exact (differentiableAt_inverse (𝕜 := ℂ) (ha.1 b).star).comp (star a) h5
        exact ((hH.mono interior_subset).differentiableAt (isOpen_interior.mem_nhds ha.2)).comp (star a) h3
      have h4 := h2.star_star
      rw [star_star] at h4
      exact h4.differentiableWithinAt
    · intro p hp hpV hpO
      have e := conjAmbient_toAmbient p
      have h7 : p.toAmbient ∈ conjAmbient ⁻¹' O := interior_subset hpO
      have h8 : conjAmbient p.toAmbient ∈ interior V := hpV.2
      have h5 : p.conj.toAmbient ∈ V := e ▸ interior_subset h8
      have h6 : p.conj.toAmbient ∈ O := e ▸ (h7 : conjAmbient p.toAmbient ∈ O)
      show star (f p.conj) = star (H (conjAmbient p.toAmbient))
      rw [he p.conj hp.conj h5 h6, e]

end PairOn

namespace RegularFamily

variable {π c : CubeGrid n} (E : RegularFamily N π c)

/-- **The real part of a family of regular terms** `½(𝐄(X, q, z) + \overline{𝐄(X, q̄, z)})`. -/
def realPart : RegularFamily N π c := ⟨fun X q z => 1 / 2 * (E X q z + star (E X q.conj z))⟩

theorem realPart_apply (X : Finset π.Idx) (q : PairOn N (π.unionSites X)) (z : c.Idx) : E.realPart X q z = 1 / 2 * (E X q z + star (E X q.conj z)) := rfl

/-- The value at the pairs with values in `G` and `𝔤`. -/
theorem realPart_of_isReal {X : Finset π.Idx} {q : PairOn N (π.unionSites X)} (h : q.IsReal G) (z : c.Idx) : E.realPart X q z = ((E X q z).re : ℂ) := by
  rw [realPart_apply, h.conj_eq]
  exact Complex.ext (by simp; ring) (by simp)

/-- **The family is real at the real pairs.** -/
theorem realPart_isRealOnReal (𝔘 : PairSets N π) : E.realPart.IsRealOnReal G 𝔘 := fun _ z _ _ h =>
  (congrArg Complex.im (E.realPart_of_isReal h z)).trans (Complex.ofReal_im _)

variable {E}

/-- **The real part of a family of regular terms** has the properties of `def:regular-terms` with the same numbers, on spaces which contain the conjugates of their pairs. -/
theorem IsRegular.realPart {𝔘 : PairSets N π} {E₀ κ : ℝ} (h : E.IsRegular G 𝔘 E₀ κ) (h𝔘 : ∀ X, ∀ q ∈ 𝔘 X, q.conj ∈ 𝔘 X) : E.realPart.IsRegular G 𝔘 E₀ κ where
  holomorphicNear X hX z hz := by
    obtain ⟨O, hO, hD, h1⟩ := h.holomorphicNear X hX z hz
    obtain ⟨O', hO', hD', h2⟩ := (h.holomorphicNear X hX z hz).conj (h𝔘 X)
    refine ⟨O ∩ O', hO.inter hO', subset_inter hD hD', fun q hq hqO => ?_⟩
    obtain ⟨V, hV, H, hH, e⟩ := h1 q hq hqO.1
    obtain ⟨V', hV', H', hH', e'⟩ := h2 q hq hqO.2
    refine ⟨V ∩ V', inter_mem hV hV', fun a => 1 / 2 * (H a + H' a), ((hH.mono inter_subset_left).add (hH'.mono inter_subset_right)).const_mul _, fun p hp hpV hpO => ?_⟩
    exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + b)) (e p hp hpV.1 hpO.1) (e' p hp hpV.2 hpO.2)
  gauge_invariant X hX z hz q hq w hw := by
    rw [realPart_apply, realPart_apply, PairOn.conj_gauge hw, h.gauge_invariant X hX z hz q hq w hw, h.gauge_invariant X hX z hz _ (h𝔘 X q hq) w hw]
  norm_le X hX z hz q hq := by
    have a1 := h.norm_le X hX z hz q hq
    have a2 := h.norm_le X hX z hz _ (h𝔘 X q hq)
    have a3 : ‖E X q z + star (E X q.conj z)‖ ≤ ‖E X q z‖ + ‖E X q.conj z‖ := (norm_add_le _ _).trans_eq (by rw [norm_star])
    rw [realPart_apply, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith only [a1, a2, a3]
  translationCovariant X hX hf u z hz z' hz' q hq hq' := by
    have e : (q.translate (π.centre u) (π.unionSites_vadd u X)).conj = q.conj.translate (π.centre u) (π.unionSites_vadd u X) := rfl
    have a := h.translationCovariant X hX hf u z hz z' hz' q hq hq'
    have b := h.translationCovariant X hX hf u z hz z' hz' q.conj (h𝔘 X q hq) (h𝔘 _ _ hq')
    exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) a b
  permutationCovariant σ X hX z hz z' hz' q hq hqr hq' := by
    have e := PairOn.conj_transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X) q
    have a := h.permutationCovariant σ X hX z hz z' hz' q hq hqr hq'
    have b := h.permutationCovariant σ X hX z hz z' hz' q.conj (h𝔘 X q hq) (hqr.conj_eq.symm ▸ hqr) (e ▸ h𝔘 _ _ hq')
    refine congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) a ?_
    exact (congrArg (fun p => E _ p z') e).trans b

variable (E) in
/-- **The sum of the real parts at a gauge field** is the real part of the sum. -/
theorem sumIn_realPart {a : ℂ} (ha : a.im = 0) (hG : G.LieInput) (Λ : Finset (Site n)) {U : Config N n} (hU : LatticeKappa.IsGField G U) (z : c.Idx) :
    E.realPart.sumIn a hG Λ U z = ((E.sumIn a hG Λ U z).re : ℂ) := by
  unfold sumIn
  rw [Complex.re_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun X _ => E.realPart_of_isReal (PairOn.isReal_ofCurrent hG ha hU) z

/-- **The sums of the real parts are covariant** if those of the family are. -/
theorem SumCovariant.realPart [NeZero N] {C : CubeSystem} {hG : G.LieInput} {j : ℕ} {hj : j ≤ C.k} {a : ℝ} {𝔘 : PairSets N (C.pi j hj)} {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    (h : E.SumCovariant hG hj a 𝔘) : E.realPart.SumCovariant hG hj a 𝔘 := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun r U U' hU e h1 h2 => ?_⟩
  have hU1 : LatticeKappa.IsGField G (U.cast C.size_eq_N0) := by
    obtain ⟨B, -, -, hm⟩ := hU
    exact hm.1.1
  have hU2 : LatticeKappa.IsGField G (U'.cast C.size_eq_N0) := by
    rw [e]
    intro ν y
    show (if r.P.neg (r.P.σ.symm ν) then _ else _) ∈ G.carrier
    split_ifs
    · exact G.carrier.inv_mem (hU1 _ _)
    · exact hU1 _ _
  have key : ∀ V : Config N C.size, LatticeKappa.IsGField G V → ∑ z, E.realPart.sumIn (C.spacing 0) hG Finset.univ V z = ((∑ z, E.sumIn (C.spacing 0) hG Finset.univ V z).re : ℂ) := fun V hV => by
    rw [Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ => E.sumIn_realPart (Complex.ofReal_im _) hG _ hV z
  rw [key U' ((LatticeKappa.isGField_cast _).1 hU2), key U ((LatticeKappa.isGField_cast _).1 hU1), h r U U' hU e h1 h2]

end RegularFamily

end CoreLean.WilsonLoop

end
