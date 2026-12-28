module

public import CoreLean.LGStmt
public import CoreLean.GridSR

@[expose] public section

/-! # The family of `lem:logarithm-walks` under grid maps

The family of `log Γ_S` is `1_S(−∫_0^{γ_r}K₁(x) dx ∪ −e^{-1}T₀)1_S` (`log_walks_perS`), with `T₀ = lgT0(1/γ_r)` the
family of `s^{-1}((1_S + sΓ)^{-1} − 1_S)` at `s₀ = 1/γ_r` and `e` the degrees of its terms (`lgE`). The factor `e^{-1}`
depends on the index; the bijection of `eq:walk-locality` preserves the degrees, but that is read off the terms: a term
of degree `e` at `s` is `(sγ_r)^e` times the term at `1/γ_r` (`lgT0_scale`, the scaling of the proof of
`log_large_core`), so `e^{-1}T₀ = ∫_0^{1/γ_r}s^{-1}lgT0(s) ds` (`integral_scaled_pow`, `lgE_pos`), an integral over the
parameter of a family with one bijection for all `s` (`famTransportP_lgT0`), which is carried by
`famTransport_integral` (the integrand is a polynomial in `s`, `lgT0_integrable`). So the family is carried
(`famTransport_log`).
* `lgT0_scale`, `lgE_pos`, `lgT0_integrable`, `lgT0_inv_eq`, `WGrid.famTransportP_lgT0`, `WGrid.famTransport_log`. -/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

section Scale

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

/-- **The terms of `lgT0` at `s` are `(sγ_r)^e` times those at `1/γ_r`.** -/
lemma lgT0_scale (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW)
    (Γf : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω' : I' → RWalk hD RW)
    (Γ'f : I' → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    {γr : ℝ} (hγ : γr ≠ 0) (s : ℝ) (l : lgIdx hD ω ω') (Φ : Quad S N) :
    lgT0 hD Sset ω Γf ω' Γ'f s l Φ =
      (((s * γr) ^ lgE hD ω ω' l : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f (1 / γr) l Φ := by
  set r : ℂ := ((s * γr : ℝ) : ℂ) with hrdef
  have hrs : ∀ X : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
      (-(s : ℂ)) • X = r • ((-((1 / γr : ℝ) : ℂ)) • X) := fun X => by
    rw [smul_smul]
    congr 1
    have hγC : (γr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
    rw [hrdef]
    push_cast
    field_simp
  have hPA : ∀ (l : List I),
      l.foldr (fun ι T => ((-(s : ℂ)) • Γf ι Φ).comp T) (ContinuousLinearMap.id ℂ _) =
        r ^ l.length • l.foldr (fun ι T => ((-((1 / γr : ℝ) : ℂ)) • Γf ι Φ).comp T) (ContinuousLinearMap.id ℂ _) :=
    fun l => by
      simp only [hrs]
      rw [LGScale.foldr_smul (fun _ => r) (fun ι => (-((1 / γr : ℝ) : ℂ)) • Γf ι Φ)]
      congr 1
      simp
  have hFx : ∀ j, lfFN hD Sset ω Γf s j Φ = r ^ lgdF hD ω j • lfFN hD Sset ω Γf (1 / γr) j Φ := by
    rintro (q | l)
    · simp [lfFN, lgdF]
    · exact hPA l.1
  have hHx : ∀ q, lgHx hD Sset ω Γf ω' Γ'f s q Φ =
      r ^ (1 + lgdF hD ω q.1.2) • lgHx hD Sset ω Γf ω' Γ'f (1 / γr) q Φ := fun q => by
    show ((-(s : ℂ)) • Γ'f q.1.1 Φ).comp (lfFN hD Sset ω Γf s q.1.2 Φ) = _
    rw [hrs, hFx, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, pow_add, pow_one]
  rcases l with l | q
  · show l.1.foldr (fun ι T => ((-(s : ℂ)) • Γf ι Φ).comp T) (ContinuousLinearMap.id ℂ _) = _
    rw [hPA, Complex.ofReal_pow]
    rfl
  · show (lfFN hD Sset ω Γf s q.1.1 Φ).comp
        (q.1.2.1.foldr (fun q' T => (lgHx hD Sset ω Γf ω' Γ'f s q' Φ).comp T) (ContinuousLinearMap.id ℂ _)) = _
    simp only [hHx]
    rw [LGScale.foldr_smul (fun q' => r ^ (1 + lgdF hD ω q'.1.2)) (fun q' => lgHx hD Sset ω Γf ω' Γ'f (1 / γr) q' Φ),
      LGScale.prod_map_pow, hFx, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, ← pow_add,
      Complex.ofReal_pow]
    rfl

omit [NeZero N] in
/-- **The degrees of the terms of `lgT0` are positive.** -/
lemma lgE_pos {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) (l : lgIdx hD ω ω') :
    1 ≤ lgE hD ω ω' l := by
  rcases l with l | q
  · show 1 ≤ l.1.length
    exact List.length_pos_iff.2 l.2.1
  · show 1 ≤ lgdF hD ω q.1.1 + (q.1.2.1.map fun q' => 1 + lgdF hD ω q'.1.2).sum
    have := LGScale.one_le_sum_of_ne_nil (fun q' : ProdIdx ω' (lfN hD ω) => 1 + lgdF hD ω q'.1.2)
      (fun _ => Nat.le_add_right 1 _) q.1.2.2.1
    omega

/-- **The integrand `s^{-1}lgT0(s)` is integrable on `(0, 1/γ_r]`.** -/
lemma lgT0_integrable (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW)
    (Γf : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω' : I' → RWalk hD RW)
    (Γ'f : I' → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    {γr : ℝ} (hγ : γr ≠ 0) (l : lgIdx hD ω ω') (Φ : Quad S N) :
    Integrable (fun s => ((s⁻¹ : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f s l Φ) (volume.restrict (Ioc 0 (1 / γr))) := by
  obtain ⟨k, hk⟩ : ∃ k, lgE hD ω ω' l = k + 1 := ⟨lgE hD ω ω' l - 1, by have := lgE_pos ω ω' l; omega⟩
  have hc : Continuous fun s : ℝ => ((γr * (s * γr) ^ k : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f (1 / γr) l Φ := by
    fun_prop
  refine ((hc.integrableOn_Icc (a := 0) (b := 1 / γr)).mono_set Ioc_subset_Icc_self).congr ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only
  rw [lgT0_scale Sset ω Γf ω' Γ'f hγ s l Φ, hk, smul_smul]
  congr 1
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
  push_cast
  field_simp
  ring

/-- **`e^{-1}T₀` as an integral over the parameter**: `e^{-1}lgT0(1/γ_r) = ∫_0^{1/γ_r}s^{-1}lgT0(s) ds`. -/
lemma lgT0_inv_eq (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW)
    (Γf : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω' : I' → RWalk hD RW)
    (Γ'f : I' → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    {γr : ℝ} (hγ : 0 < γr) (l : lgIdx hD ω ω') (Φ : Quad S N) :
    (((1 : ℝ) / lgE hD ω ω' l : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f (1 / γr) l Φ =
      ∫ s in Ioc 0 (1 / γr), ((s⁻¹ : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f s l Φ := by
  have e1 : ∀ s, ((s⁻¹ : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f s l Φ =
      (s⁻¹ * (s * γr) ^ lgE hD ω ω' l : ℝ) • lgT0 hD Sset ω Γf ω' Γ'f (1 / γr) l Φ := fun s => by
    rw [lgT0_scale Sset ω Γf ω' Γ'f hγ.ne' s l Φ, smul_smul, ← Complex.ofReal_mul, ← Complex.coe_smul]
  simp_rw [e1]
  rw [integral_smul_const, integral_scaled_pow hγ (lgE_pos ω ω' l), Complex.coe_smul]

end Scale

namespace WGrid

variable (G : WGrid) {RW : ℕ} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`eq:walk-locality` for the family `lgT0(s)`**, with the parameter `s`. -/
theorem famTransportP_lgT0 {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset)
    {I I' J J' : Type} {ω : I → RWalk G.hD RW} {ω₂ : I' → RWalk G.hD' RW}
    {ν : J → RWalk G.hD RW} {ν₂ : J' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂ Γ'f₂) :
    FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (lgL G.hD ω ν)
      (lgT0 G.hD Sset ω Γf ν Γ'f) (lgL G.hD' ω₂ ν₂) (lgT0 G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hsm : ∀ {K₀ : Type} {ω₀ : K₀ → RWalk G.hD RW} {K₀' : Type} {ω₀' : K₀' → RWalk G.hD' RW}
      {A : K₀ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
      {A' : K₀' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)},
      FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₀ A ω₀' A' →
      FamTransportP (P := ℝ) G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₀
        (fun s ι Φ => (-(s : ℂ)) • A ι Φ) ω₀' (fun s ι Φ => (-(s : ℂ)) • A' ι Φ) := fun h =>
    (h.toP.comp_left (T₃ := G.transportD)
      (fun (s : ℝ) => (-(s : ℂ)) • ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
      (fun (s : ℝ) => (-(s : ℂ)) • ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ))
      fun (s : ℝ) g => (G.transportD_smul _ g).symm).congr
      (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
      (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
  have hA := FamTransportP.chains (hsm hΓ) (serW _) (fun _ => rfl) (serW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  have hN := G.famTransportP_lfFN hSs hΓ
  have hH := G.famTransportP_prodW (hsm hΓ') hN
  have hW := FamTransportP.chains hH (serW _) (fun _ => rfl) (serW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  exact hA.sumElim (G.famTransportP_prodW hN hW)

/-- **`eq:walk-locality` for the family of `lem:logarithm-walks`** (`1_S(−∫_0^{γ_r}K₁ ∪ −e^{-1}T₀)1_S`), from the
families `K₁(x)` (with one bijection for all `x`, integrable in `x` in both settings), of `lem:unit-form-walks`(i),
and of `lem:unit-second-entry`(ii), for sets `S`, `S'` corresponding near `X`, `γ_r > 0`. -/
theorem famTransport_log {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset) {γr : ℝ}
    (hγ : 0 < γr) {I I' J J' J₁ J₁' : Type} {ω : I → RWalk G.hD RW} {ω₂ : I' → RWalk G.hD' RW}
    {ν : J → RWalk G.hD RW} {ν₂ : J' → RWalk G.hD' RW} {ω₁ : J₁ → RWalk G.hD RW} {ω₁' : J₁' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {K₁ : ℝ → J₁ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₁' : ℝ → J₁' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂ Γ'f₂)
    (h₁ : FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁' K₁')
    (hI₁ : ∀ j Φ, Integrable (fun x => K₁ x j Φ) (volume.restrict (Ioc 0 γr)))
    (hI₁' : ∀ j Φ, Integrable (fun x => K₁' x j Φ) (volume.restrict (Ioc 0 γr))) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω₁ (lgL G.hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE G.hD ω ν l : ℝ) : ℂ) • lgT0 G.hD Sset ω Γf ν Γ'f (1 / γr) l Φ)) l Φ).comp
          (restrBonds Sset)))
      (Sum.elim ω₁' (lgL G.hD' ω₂ ν₂))
      (fun l Φ => (restrBonds Sset').comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁' x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE G.hD' ω₂ ν₂ l : ℝ) : ℂ) • lgT0 G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ (1 / γr) l Φ)) l Φ).comp
          (restrBonds Sset'))) := by
  have hT := G.famTransportP_lgT0 hSs hΓ hΓ'
  have hTw := (hT.comp_left (T₃ := G.transportD)
    (fun (s : ℝ) => ((s⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
    (fun (s : ℝ) => ((s⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ))
    fun (s : ℝ) g => (G.transportD_smul _ g).symm).congr
    (K₂ := fun s ι Φ => ((s⁻¹ : ℝ) : ℂ) • lgT0 G.hD Sset ω Γf ν Γ'f s ι Φ)
    (K₂' := fun s ι Φ => ((s⁻¹ : ℝ) : ℂ) • lgT0 G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ s ι Φ)
    (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
    (fun s ι Φ => by rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp])
  have hB := (G.famTransport_integral hTw (fun ι Φ => lgT0_integrable Sset ω Γf ν Γ'f hγ.ne' ι Φ)
    (fun ι Φ => lgT0_integrable Sset' ω₂ Γf₂ ν₂ Γ'f₂ hγ.ne' ι Φ)).neg G.transportD_neg
  have hB' := hB.congr (K₂ := fun l Φ => -((((1 : ℝ) / lgE G.hD ω ν l : ℝ) : ℂ) •
      lgT0 G.hD Sset ω Γf ν Γ'f (1 / γr) l Φ))
    (K₂' := fun l Φ => -((((1 : ℝ) / lgE G.hD' ω₂ ν₂ l : ℝ) : ℂ) • lgT0 G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ (1 / γr) l Φ))
    (fun l Φ => by rw [lgT0_inv_eq Sset ω Γf ν Γ'f hγ l Φ])
    (fun l Φ => by rw [lgT0_inv_eq Sset' ω₂ Γf₂ ν₂ Γ'f₂ hγ l Φ])
  have hA := (G.famTransport_integral h₁ hI₁ hI₁').neg G.transportD_neg
  exact ((hA.sumElim hB').comp_right (T₁ := G.transportD) (restrBonds Sset) (restrBonds Sset')
    fun g => G.restrBonds_tr hSs g).comp_left (T₃ := G.transportD) (restrBonds Sset) (restrBonds Sset')
    fun g => G.restrBonds_tr hSs g

end WGrid

end GridMaps
end CoreLean
