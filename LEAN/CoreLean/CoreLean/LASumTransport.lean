module

public import CoreLean.LAT2Transport
public import CoreLean.RemSumLocal
public import CoreLean.LAPotentials

@[expose] public section

/-! # The sums of the potentials under bijections of their index sets

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "`V_g`, `V_J` are sums over `Y` formed from the
field, the unit maps and `ζ_□`, carried", and so are the sums `eq:potential-pair` of the constituents. The potentials
are finite sums of terms over index sets filtered by the region `Y` (`Vg`, `VJ`, `Vcons`). When the filtered index sets
of the two settings are in bijection and the terms correspond — at the transported argument `TA` on a neighbourhood of
`0` containing `A`, analytic at `0` in the second setting, for the parts with the second-order subtraction (`T2_comp`)
— the potentials agree (`Vg_transport`, `VJ_transport`, `Vcons_transport`).
* `sum_filter_equiv`, `Vg_transport`, `VJ_transport`, `Vcons_transport`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

/-- **Sums over filtered index sets in bijection.** -/
lemma sum_filter_equiv {κ κ' M : Type*} [AddCommMonoid M] (s : Finset κ) (s' : Finset κ') (f : κ → M) (f' : κ' → M)
    (e : {k // k ∈ s} ≃ {k' // k' ∈ s'}) (h : ∀ k, f' (e k) = f k) : ∑ k' ∈ s', f' k' = ∑ k ∈ s, f k := by
  rw [← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv e.symm _ _ fun k' => by rw [← h (e.symm k'), Equiv.apply_symm_apply]

variable {ι F ι' F' : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Fintype ι'] [DecidableEq ι'] [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-- **`V_g` under bijections of its index sets** (see the module documentation). -/
theorem Vg_transport {κ κ' α α' π π' : Type*} [DecidableEq α] [DecidableEq α'] (T : (ι → F) →L[ℂ] (ι' → F'))
    (g : ℂ) {K : Finset κ} {Yc : κ → Finset α} {t : κ → Finset α → (ι → F) → ℂ} {Py : Finset π}
    {Yy : π → Finset α} {Gy : π → (ι → F) → ℂ} {K' : Finset κ'} {Yc' : κ' → Finset α'}
    {t' : κ' → Finset α' → (ι' → F') → ℂ} {Py' : Finset π'} {Yy' : π' → Finset α'} {Gy' : π' → (ι' → F') → ℂ}
    (Y : Finset α) (Y' : Finset α') {O : Set (ι → F)} (hO : O ∈ 𝓝 (0 : ι → F)) {A : ι → F} (hA : A ∈ O)
    (eK : {k // k ∈ K.filter (fun k => Yc k ⊆ Y)} ≃ {k' // k' ∈ K'.filter (fun k' => Yc' k' ⊆ Y')})
    (ht : ∀ k B, B ∈ O → t' (eK k) (Y' \ Yc' (eK k)) (T B) = t k (Y \ Yc k) B)
    (htan : ∀ k, AnalyticAt ℂ (t' (eK k) (Y' \ Yc' (eK k))) 0)
    (eP : {y // y ∈ Py.filter (fun y => Yy y = Y)} ≃ {y' // y' ∈ Py'.filter (fun y' => Yy' y' = Y')})
    (hG : ∀ y B, B ∈ O → Gy' (eP y) (T B) = Gy y B) (hGan : ∀ y, AnalyticAt ℂ (Gy' (eP y)) 0) :
    Vg g K' Yc' t' Py' Yy' Gy' Y' (T A) = Vg g K Yc t Py Yy Gy Y A := by
  unfold Vg
  congr 2
  · refine sum_filter_equiv _ _ (fun k => t k (Y \ Yc k) A - T2 (t k (Y \ Yc k)) A)
      (fun k' => t' k' (Y' \ Yc' k') (T A) - T2 (t' k' (Y' \ Yc' k')) (T A)) eK fun k => ?_
    rw [ht k A hA, T2_comp T _ _ (htan k) (Filter.mem_of_superset hO fun B hB => ht k B hB) A]
  · refine sum_filter_equiv _ _ (fun y => Gy y A - T2 (Gy y) A)
      (fun y' => Gy' y' (T A) - T2 (Gy' y') (T A)) eP fun y => ?_
    rw [hG y A hA, T2_comp T _ _ (hGan y) (Filter.mem_of_superset hO fun B hB => hG y B hB) A]

/-- **`V_J` under a bijection of its index set.** -/
theorem VJ_transport {ρ ρ' α α' : Type*} [DecidableEq α] [DecidableEq α'] (T : (ι → F) → (ι' → F'))
    {R : Finset ρ} {Yr : ρ → Finset α} {Jr : ρ → (ι → F) → ℂ} {R' : Finset ρ'} {Yr' : ρ' → Finset α'}
    {Jr' : ρ' → (ι' → F') → ℂ} (Y : Finset α) (Y' : Finset α') (A : ι → F)
    (eR : {r // r ∈ R.filter (fun r => Yr r = Y)} ≃ {r' // r' ∈ R'.filter (fun r' => Yr' r' = Y')})
    (hJ : ∀ r, Jr' (eR r) (T A) = Jr r A) :
    VJ R' Yr' Jr' Y' (T A) = VJ R Yr Jr Y A := by
  unfold VJ
  exact sum_filter_equiv _ _ (fun r => Jr r A) (fun r' => Jr' r' (T A)) eR hJ

/-- **The sums of the constituents under bijections of their index sets.** -/
theorem Vcons_transport {α α' κ κ' M : Type*} [DecidableEq α] [DecidableEq α'] [AddCommMonoid M]
    {𝒰 : Finset α} {K₁₂ K₃ : Finset κ} {C : κ → Finset α} {e : Finset α → Finset α} {t : κ → Finset α → M}
    {𝒰' : Finset α'} {K₁₂' K₃' : Finset κ'} {C' : κ' → Finset α'} {e' : Finset α' → Finset α'}
    {t' : κ' → Finset α' → M} (Y : Finset α) (Y' : Finset α')
    (e₁ : {k // k ∈ K₁₂.filter (fun k => C k ⊆ Y)} ≃ {k' // k' ∈ K₁₂'.filter (fun k' => C' k' ⊆ Y')})
    (h₁ : ∀ k, t' (e₁ k) (Y' \ C' (e₁ k)) = t k (Y \ C k))
    (eY : {Y₀ // Y₀ ∈ 𝒰.powerset.filter (fun Y₀ => e Y₀ = Y)} ≃
      {Y₀' // Y₀' ∈ 𝒰'.powerset.filter (fun Y₀' => e' Y₀' = Y')})
    (e₃ : ∀ Y₀ : {Y₀ // Y₀ ∈ 𝒰.powerset.filter (fun Y₀ => e Y₀ = Y)}, {k // k ∈ K₃.filter (fun k => C k ⊆ Y₀.1)} ≃
      {k' // k' ∈ K₃'.filter (fun k' => C' k' ⊆ (eY Y₀).1)})
    (h₃ : ∀ (Y₀ : {Y₀ // Y₀ ∈ 𝒰.powerset.filter (fun Y₀ => e Y₀ = Y)}) k, t' (e₃ Y₀ k) ((eY Y₀).1 \ C' (e₃ Y₀ k)) = t k (Y₀.1 \ C k)) :
    Vcons 𝒰' K₁₂' K₃' C' e' t' Y' = Vcons 𝒰 K₁₂ K₃ C e t Y := by
  unfold Vcons
  congr 1
  · exact sum_filter_equiv _ _ (fun k => t k (Y \ C k)) (fun k' => t' k' (Y' \ C' k')) e₁ h₁
  · refine sum_filter_equiv _ _
      (fun Y₀ => ∑ k ∈ K₃.filter (fun k => C k ⊆ Y₀), t k (Y₀ \ C k))
      (fun Y₀' => ∑ k' ∈ K₃'.filter (fun k' => C' k' ⊆ Y₀'), t' k' (Y₀' \ C' k')) eY fun Y₀ => ?_
    exact sum_filter_equiv _ _ (fun k => t k (Y₀.1 \ C k))
      (fun k' => t' k' ((eY Y₀).1 \ C' k')) (e₃ Y₀) (h₃ Y₀)

end RemainderLocal
end CoreLean
