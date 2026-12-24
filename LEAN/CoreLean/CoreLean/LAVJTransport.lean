module

public import CoreLean.LASumTransport
public import CoreLean.RemVQuadDef
public import CoreLean.LAJacTransport

@[expose] public section

/-! # The Jacobian part `𝐕_J(Y)` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): `𝐕'_J(τ(Y); τ_*q, τ_*A) = 𝐕_J(Y; q, A)`. The configurations
of the two quadruples correspond on `X̂` (`U'(μ, τx) = U(μ, x)`), so they agree on every box inside `X̂` about
corresponding sites (`agreeOn_of_map`). The base sites of the bonds of the Jacobian terms with the union `Y` lie within
`h` of a site whose fine site is deep in `X̂` (the union is about the first end of the central bond), so the boxes of
`jacRW_transport_inl/inr` lie in `X̂` when `(2h + 1)^n(24h + 6) ≤ 2L^{m_M+n}` (`base_props`), and the bijection of the
bonds (`rBondsEquiv`) with `VJ_transport` gives the transport of `𝐕_J` (`VJQ_transport`).
* `filterInstEquiv`, `mem_filter_inst`, `agreeOn_of_map`, `base_props`, `VJQ_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

namespace WGrid

variable {N : ℕ} [NeZero N] {G : WGrid}

/-- The subtypes of the filters of a finite set by one predicate with two decidability instances. -/
def filterInstEquiv {α : Type*} (s : Finset α) (p : α → Prop) (i₁ i₂ : DecidablePred p) :
    {r // r ∈ @Finset.filter α p i₁ s} ≃ {r // r ∈ @Finset.filter α p i₂ s} :=
  Equiv.subtypeEquivRight fun r => (@Finset.mem_filter α p i₁ s r).trans (@Finset.mem_filter α p i₂ s r).symm

/-- Membership in a filter with any decidability instance. -/
lemma mem_filter_inst {α : Type*} {s : Finset α} {p : α → Prop} (i : DecidablePred p) {a : α}
    (h : a ∈ @Finset.filter α p i s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p i s a).1 h

/-- **Configurations corresponding on `X̂` agree on the boxes inside `X̂` about corresponding sites.** -/
lemma agreeOn_of_map {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hUτ : ∀ x ∈ G.X, ∀ μ, U' (G.τ.σ μ) (G.τ.map x) = U μ x) {x : Site (SequenceAverages.N0 G.T)} (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ G.X)
    (hR : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hR' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    AgreeP G.τ.σ U U' x (G.τ.map x) R := by
  have hx : x ∈ G.X := by
    have := hbox 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  intro v hv μ
  have hw : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by linarith only [hv i, hR]
  have hw' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by linarith only [hv i, hR']
  rw [← G.τ.map_ofs hx (hbox v hv) hw hw']
  exact hUτ _ (hbox v hv) μ

/-- **The boxes about a site near a deep site**: if the fine sites within `2L^{m_M+n}` of the fine site of `z₀` lie in
`X̂` and `|s| ≤ h`, then the fine sites of the box of the radius `D` about `z₀ + s` lie in `X̂`, and the configurations
agree on the box of the radius `radL_n(R)` about its fine site, when `(2h + 1)^n(h + D)` and `(2h + 1)^n(R + 8h + 2)`
are at most `2L^{m_M+n}`. -/
lemma base_props {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hUτ : ∀ x ∈ G.X, ∀ μ, U' (G.τ.σ μ) (G.τ.map x) = U μ x) (h1 : 1 ≤ hS G.T) (D R : ℕ)
    (hDb : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((hS G.T : ℕ) : ℤ) + (D : ℤ)) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (hRb : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((R : ℤ) + 8 * ((hS G.T : ℕ) : ℤ) + 2) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    {z₀ : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)}
    (hd : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n z₀) w ∈ G.X)
    (s : Fin 4 → ℤ) (hs : ∀ i, |s i| ≤ ((hS G.T : ℕ) : ℤ)) :
    (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs (ofs z₀ s) v) ∈ G.X) ∧
    AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n (ofs z₀ s)) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (ofs z₀ s)))
      (radL (hS G.T) G.n R) := by
  set Q : ℤ := (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) with hQ
  set P : ℤ := ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) with hP
  set hT : ℤ := ((hS G.T : ℕ) : ℤ) with hhT
  have hQ0 : 0 ≤ Q := Int.natCast_nonneg _
  have hT0 : 0 ≤ hT := Int.natCast_nonneg _
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [ofs_ofs, upN_ofs _ _ _ _ G.n_le_kT]
    refine hd _ fun i => ?_
    have hsv : |(s + v) i| ≤ hT + D := by
      rw [Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hs i) (hv i))
    show |Q * (s + v) i| ≤ 2 * P
    rw [abs_mul, abs_of_nonneg hQ0]
    exact (mul_le_mul_of_nonneg_left hsv hQ0).trans hDb
  · set ρ := radL (hS G.T) G.n R with hρ
    have hρle : (ρ : ℤ) ≤ Q * ((R : ℤ) + 7 * hT + 2) := by
      have := radL_le (hS G.T) h1 G.n R
      have h2 : (ρ : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((R + 7 * hS G.T + 2 : ℕ) : ℤ) := by
        exact_mod_cast this
      rw [hQ, hhT]; push_cast at h2 ⊢; exact h2
    have hQh : Q * hT + ρ ≤ 2 * P := by
      have e : Q * ((R : ℤ) + 8 * hT + 2) = Q * hT + Q * ((R : ℤ) + 7 * hT + 2) := by ring
      linarith only [hρle, hRb, e]
    have hQT : 0 ≤ Q * hT := mul_nonneg hQ0 hT0
    have hP0 : 0 ≤ P := Int.natCast_nonneg _
    have h6 : 2 * (3 * P) < (SequenceAverages.N0 G.T : ℤ) := by rw [hP]; exact_mod_cast hsm
    have h6' : 2 * (3 * P) < (SequenceAverages.N0 G.T' : ℤ) := by rw [hP]; exact_mod_cast hsm'
    refine agreeOn_of_map hUτ ρ (fun w hw => ?_) (by linarith only [hQh, hQT, hP0, h6])
      (by linarith only [hQh, hQT, hP0, h6'])
    rw [upN_ofs _ _ _ _ G.n_le_kT, ofs_ofs]
    refine hd _ fun i => ?_
    show |Q * s i + w i| ≤ 2 * P
    have h2 : |Q * s i| ≤ Q * hT := by rw [abs_mul, abs_of_nonneg hQ0]; exact mul_le_mul_of_nonneg_left (hs i) hQ0
    exact (abs_add_le _ _).trans (by linarith only [h2, hw i, hQh])

/-- **`𝐕_J` under a grid map**: `𝐕'_J(cellMap '' Y; q', τ_*A) = 𝐕_J(Y; q, A)` for quadruples whose configurations
correspond on `X̂`, frames corresponding on the sites over `X̂`, and `Y` a set of cells of `π_n` whose fine sites lie
deep in `X̂`. -/
theorem VJQ_transport {GG : GaugeGroup N} (hG : GG.LieInput) (hmM : G.S'.mM = G.S.mM)
    (hn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (Y : Finset (Tor (ellT G.T.L G.T.mT)))
    (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (h1 : 1 ≤ hS G.T)
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((24 * hS G.S + 6 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hUτ : ∀ x ∈ G.X, ∀ μ, Φ'.U (G.τ.σ μ) (G.τ.map x) = Φ.U μ x)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)) :
    VJQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (rUnion G.S' G.n) Φ' (Y.image G.cellMap) (G.transportNL A) =
      VJQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (rUnion G.S G.n) Φ Y A := by
  have hST : hS G.T = hS G.S := rfl
  set Q : ℤ := (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) with hQ
  set P : ℤ := ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) with hP
  set hT : ℤ := ((hS G.T : ℕ) : ℤ) with hhT
  have hQ0 : 0 ≤ Q := Int.natCast_nonneg _
  have hT0 : 0 ≤ hT := Int.natCast_nonneg _
  have hP0 : 0 ≤ P := Int.natCast_nonneg _
  have hDP' : Q * (24 * hT + 6) ≤ 2 * P := by
    have : ((24 * hS G.S + 6 : ℕ) : ℤ) = 24 * hT + 6 := by rw [hhT, hST]; push_cast; ring
    rw [← this]; exact hDP
  have h6 : 2 * (3 * P) < (SequenceAverages.N0 G.T : ℤ) := by rw [hP]; exact_mod_cast hsm
  have h6' : 2 * (3 * P) < (SequenceAverages.N0 G.T' : ℤ) := by rw [hP]; exact_mod_cast hsm'
  -- the bounds of the boxes
  have hQh : Q * hT ≤ 2 * P := (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hhP : Q * hT ≤ 2 * P := hQh
  have hsN : 2 * (Q * hT) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQh, h6, hP0]
  have hsN' : 2 * (Q * hT) < (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQh, h6', hP0]
  have hQD : Q * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) ≤ 2 * P := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * hT + 4 := by rw [hhT, hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * (Q * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQD, h6, hP0]
  have hsD' : 2 * (Q * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQD, h6', hP0]
  have hDb : Q * (hT + (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) ≤ 2 * P := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * hT + 4 := by rw [hhT, hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hRb : Q * ((((16 * hS G.S + 4 : ℕ) : ℕ) : ℤ) + 8 * hT + 2) ≤ 2 * P := by
    have e : (((16 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 16 * hT + 4 := by rw [hhT, hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  unfold VJQ
  refine RemainderLocal.VJ_transport (G.transportNL) Y (Y.image G.cellMap) A
    ((filterInstEquiv _ _ _ _).trans
      ((rBondsEquiv hmM hn hn' hvd hsm hsm' Y hreg cset bset cset' bset' hbset hcset hhP hsN hsN' hYL).trans
        (filterInstEquiv _ _ _ _))) fun r => ?_
  obtain ⟨r, hr⟩ := r
  obtain ⟨-, hY⟩ := mem_filter_inst _ hr
  show jacRW hG cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k Φ'.U G.n) g (G.rbMap r) (G.transportNL A) =
    jacRW hG cset bset rM (Vq (hS G.T) G.T.mT G.T.k Φ.U G.n) g r A
  cases r with
  | inl c =>
    set z₀ : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) :=
      ofs (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2) (Pi.single c.1 hT) with hz₀
    have hY2 : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
        (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z₀)) = Y := (union_eq z₀).symm.trans hY
    have hd := ysite_X Y hreg hsm _ hY2
    have e : ofs z₀ (Pi.single c.1 (-hT)) = MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2 := by
      rw [hz₀, ofs_ofs, ← Pi.single_add, add_neg_cancel, Pi.single_zero, GridMaps.ofs_zero]
    obtain ⟨hz, hA⟩ := base_props hUτ h1 _ _ hDb hRb hsm hsm' hd (Pi.single c.1 (-hT)) fun i => by
      by_cases hi : i = c.1
      · subst hi; rw [Pi.single_eq_same, abs_neg, abs_of_nonneg hT0]
      · rw [Pi.single_eq_of_ne hi, abs_zero]; exact hT0
    rw [e] at hz hA
    exact jacRW_transport_inl hG cset bset cset' bset' hbset hcset hsN hsN' rM g Φ.U Φ'.U hRn hRn'
      (17 * hS G.S + 4) le_rfl hsD hsD' hz hA A
  | inr b =>
    set z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) := b.2 with hzb
    have hY2 : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
        (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z)) = Y := (union_eq z).symm.trans hY
    have hd := ysite_X Y hreg hsm _ hY2
    obtain ⟨hz, hA⟩ := base_props hUτ h1 _ _ hDb hRb hsm hsm' hd 0 fun i => by
      rw [Pi.zero_apply, abs_zero]; exact hT0
    rw [GridMaps.ofs_zero] at hz hA
    exact jacRW_transport_inr hG cset bset cset' bset' hbset hcset hsN hsN' rM g Φ.U Φ'.U hRn hRn'
      (17 * hS G.S + 4) le_rfl hsD hsD' hz hA A

end WGrid
end GridMaps
end CoreLean
