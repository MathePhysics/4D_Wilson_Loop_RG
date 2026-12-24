module

public import CoreLean.PairTerms11

@[expose] public section

/-! # `lem:pair-terms`(iii): the sums `𝖹(X; ·)` under a grid map

BALABAN_CORE.tex, proof of `lem:pair-terms`(iii): "Hence `X'_{τ(c)} = τ(X_c) = τ(X)`; and since the bonds `c'` with
`X'_{c'} = τ(X)` have both ends in `τ(X)`, they are the images of the bonds `c` with `X_c = X`, positive bonds being
carried to positive bonds by the translation of the lifts. For these bonds `Mⁿ(τ_*𝐔) = τ_*Mⁿ(𝐔)` on the bonds of
`Δ'_{τ(c)} = τ(Δ'_c)`, the map `q'_{τ(c)}` at `τ_*𝐔` is `q_c` at `𝐔`, as a map of `𝔤^c`, and the transport of a gauge
transformation `u` as in Lemma `lem:jacobian-factor`(i) for `c` is one for `τ(c)`, with the same map `E_c`; so
`𝗓'_{τ(c)}(τ_*𝐔) = 𝗓_c(𝐔)`, and the sums `eq:jacobian-polymer` agree."

A bond `c` of `T^{(n+1)}` is given by its direction and the site `c.2` of `T^{(n+1)}`, whose first end `up(c.2)` in
`T^{(n)}` sits at the fine site `x₀ = upN(up c.2)`. Its image `τc` (`WGrid.bondMap`) has the same direction and the site
of `T'^{(n+1)}` above `τₙ(up c.2)` (`range_up_corr`). For `X_c = X` the fine site `x₀` lies in `X`, `X'_{τc} = X'`
(`Xc_map_iff`), and the bonds `c'` with `X'_{c'} = X'` are the images (their first ends lie in `τ(X)`, at the image of a
fine site of `X` on the lattice of the scale `n`). The number `𝗓_c = 𝗓(Vⁿ, up c.2)` reads `Vⁿ = Mⁿ(𝐔)` through the map
`q_c` on the box of the radius `7h + 2` about `up c.2` (`qc_agree`); `Mⁿ` there reads the fine configuration on the box
of the radius `radL_n(7h + 2) ≤ Ma_n/a₀` about `x₀` (`Vq_agree`), which lies in `X` (`ofs_mem_Xc`), where the two
configurations correspond. So the terms agree (`WGrid.zJ_bondMap`) and so do the sums (`WGrid.zsum_map`).
* `ofs_mem_Xc`, `upN_inj`, `WGrid.bondMap`, `WGrid.up_bondMap`, `WGrid.zJ_bondMap`, `WGrid.zsum_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies LatticePaths GridMaps RetainedSmallField
  MultiscaleAverages RetainedUnit

variable {N : ℕ} [NeZero N]

/-- The fine sites within `Ma_n` of `x₀` lie in `X_c` for `c₋` at `x₀`. -/
lemma ofs_mem_Xc {S : SeqDom} {n : ℕ} (hmn : S.mM + 1 + n ≤ S.mT + S.k) (x₀ : Site (SequenceAverages.N0 S))
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ ((S.L ^ (S.mM + n) : ℕ) : ℤ)) : S.ef (ofs x₀ v) ∈ Xc S n (S.ef x₀) :=
  (mem_Xc_iff x₀ _).2 ⟨v, hv, sameCell_refl hmn _⟩

omit [NeZero N] in
/-- `upN` is injective on the sites of a level. -/
lemma upN_inj {S : SeqDom} {j : ℕ} (hj : j ≤ S.k) {a b : Site (nn (hS S) S.mT S.k j)}
    (h : upN (hS S) S.mT S.k j a = upN (hS S) S.mT S.k j b) : a = b := by
  rw [upN_eq_upTo, upN_eq_upTo, ← RetainedUnit.ups_eq_upTo, ← RetainedUnit.ups_eq_upTo] at h
  exact RetainedUnit.ups_injective' _ _ _ j hj h

omit [NeZero N] in
/-- **`𝗓` reads the configuration through `q_c`.** -/
lemma zJ_eq_of_qc {Gg : GaugeGroup N} (hG : Gg.LieInput) {n n' : ℕ} {V : Config N n} {V' : Config N n'}
    {y : Site n} {y' : Site n'} {μ μ' : Fin 4} {h : ℕ} (hq : qc V' y' μ' h = qc V y μ h) :
    JacF.zJ hG V' y' μ' h = JacF.zJ hG V y μ h := by
  unfold JacF.zJ JacF.L4q
  rw [hq]

namespace WGrid

variable (Γ : WGrid)

/-- **The image of a bond of `T^{(n+1)}`**: the direction `σμ`, at the site of `T'^{(n+1)}` above `τₙ(up c.2)`. -/
def bondMap (c : Fin 4 × Site (nn (hS Γ.S) Γ.S.mT Γ.S.k (Γ.n + 1))) :
    Fin 4 × Site (nn (hS Γ.S') Γ.S'.mT Γ.S'.k (Γ.n + 1)) :=
  (Γ.τ.σ c.1, if h : ∃ y', up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n y' = Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c.2) then h.choose
    else 0)

/-- **The first end of the image bond is the image of the first end.** -/
lemma up_bondMap (c : Fin 4 × Site (nn (hS Γ.S) Γ.S.mT Γ.S.k (Γ.n + 1)))
    (hc : upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2) ∈ Γ.X) :
    up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (WGrid.bondMap Γ c).2 = Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c.2) := by
  have h : ∃ y', up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n y' = Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c.2) :=
    (Γ.range_up_corr hc).1 ⟨c.2, rfl⟩
  unfold bondMap
  rw [dif_pos h]
  exact h.choose_spec

/-- **The numbers `𝗓` at a bond and at its image agree**, when the fine configurations correspond on the box of the
radius `Ma_n` about the fine site of the first end, which lies in `X`. -/
theorem zJ_bondMap {Gg : GaugeGroup N} (hG : Gg.LieInput) {U : Config N (SequenceAverages.N0 Γ.T)}
    {U' : Config N (SequenceAverages.N0 Γ.T')} (hMw7 : 7 * Γ.S.L ≤ Γ.S.L ^ Γ.S.mM)
    (c : Fin 4 × Site (nn (hS Γ.S) Γ.S.mT Γ.S.k (Γ.n + 1)))
    (hc : upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2) ∈ Γ.X)
    (hball : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((Γ.S.L ^ (Γ.S.mM + Γ.n) : ℕ) : ℤ)) →
      ofs (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2)) v ∈ Γ.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((Γ.S.L ^ (Γ.S.mM + Γ.n) : ℕ) : ℤ)) →
      (∀ i, 2 * |v i| < (SequenceAverages.N0 Γ.T : ℤ)) ∧ (∀ i, 2 * |v i| < (SequenceAverages.N0 Γ.T' : ℤ)))
    (hUU : ∀ x ∈ Γ.X, ∀ μ, U' (Γ.τ.σ μ) (Γ.τ.map x) = U μ x) :
    JacF.zJ hG (Vq (hS Γ.S') Γ.S'.mT Γ.S'.k U' Γ.n) (RetainedUnit.cm (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (WGrid.bondMap Γ c))
        (WGrid.bondMap Γ c).1 (hS Γ.S') =
      JacF.zJ hG (Vq (hS Γ.S) Γ.S.mT Γ.S.k U Γ.n) (RetainedUnit.cm (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c) c.1 (hS Γ.S) := by
  have hh : hS Γ.S' = hS Γ.S := Γ.hS_eq
  have hcm : RetainedUnit.cm (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (WGrid.bondMap Γ c) =
      Γ.τn (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2) := WGrid.up_bondMap Γ c hc
  have h1 : 1 ≤ hS Γ.T := Γ.hS_pos
  -- the fine configurations agree on the box of the radius `radL_n(7h + 2)` about `x₀`
  have hrad : radL (hS Γ.T) Γ.n (7 * hS Γ.T + 2) ≤ Γ.S.L ^ (Γ.S.mM + Γ.n) := by
    have h2 := radL_le (hS Γ.T) h1 Γ.n (7 * hS Γ.T + 2)
    have hL := SequenceAverages.L_eq Γ.T
    have hLT : Γ.T.L = Γ.S.L := rfl
    rw [← hL, hLT] at h2
    have h3 : 7 * hS Γ.T + 2 + 7 * hS Γ.T + 2 ≤ 7 * Γ.S.L := by rw [← hLT, hL]; omega
    calc radL (hS Γ.T) Γ.n (7 * hS Γ.T + 2) ≤ Γ.S.L ^ Γ.n * (7 * hS Γ.T + 2 + 7 * hS Γ.T + 2) := h2
      _ ≤ Γ.S.L ^ Γ.n * (7 * Γ.S.L) := Nat.mul_le_mul_left _ h3
      _ ≤ Γ.S.L ^ Γ.n * Γ.S.L ^ Γ.S.mM := Nat.mul_le_mul_left _ hMw7
      _ = Γ.S.L ^ (Γ.S.mM + Γ.n) := by rw [← pow_add, add_comm]
  have hA : AgreeP Γ.τ.σ U U' (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2))
      (Γ.τ.map (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2)))
      (radL (hS Γ.T) Γ.n (7 * hS Γ.T + 2)) := fun v hv μ => by
    have hv' : ∀ i, |v i| ≤ ((Γ.S.L ^ (Γ.S.mM + Γ.n) : ℕ) : ℤ) := fun i =>
      (hv i).trans (by exact_mod_cast hrad)
    rw [← Γ.τ.map_ofs hc (hball v hv') (hsm v hv').1 (hsm v hv').2]
    exact hUU _ (hball v hv') μ
  have hV := Γ.Vq_agree hc (7 * hS Γ.T + 2) hA
  have hq := qc_agreeP hV (hS Γ.T) le_rfl (Γ.lev_small Γ.n (Nat.lt_succ_self _))
    (Γ.lev_small' Γ.n (Nat.lt_succ_self _)) c.1
  rw [hcm]
  refine (congrArg (JacF.zJ hG (Vq (hS Γ.S') Γ.S'.mT Γ.S'.k U' Γ.n) (Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c.2)) (Γ.τ.σ c.1))
    hh).trans ?_
  exact zJ_eq_of_qc hG hq


/-- **The sums `𝖹` of `X` and of `X'` agree** (see the module documentation): for unions `X`, `X'` of cells of `π_{n+1}`
whose fine sites correspond (`X` the set of the grid map), the two settings with the same `M`, and fine configurations
which correspond on `X`, the sums of the numbers `𝗓` over the bonds `c` with `X_c = X` and over those with
`X'_{c'} = X'` agree. -/
theorem zsum_map {Gg : GaugeGroup N} (hG : Gg.LieInput) (hMM : Γ.S'.mM = Γ.S.mM)
    (hmn : Γ.S.mM + 1 + Γ.n ≤ Γ.T.mT + Γ.T.k) (hmn' : Γ.S.mM + 1 + Γ.n ≤ Γ.T'.mT + Γ.T'.k)
    (hv : Γ.τ.isId = false → ∀ μ, ((Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) : ℕ) : ℤ) ∣ Γ.τ.v μ)
    (hN : 6 * Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) ≤ SequenceAverages.N0 Γ.T)
    (hN' : 6 * Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) ≤ SequenceAverages.N0 Γ.T') (hMw7 : 7 * Γ.S.L ≤ Γ.S.L ^ Γ.S.mM)
    {C : Set (Tor (ellT Γ.T.L Γ.T.mT))}
    (hCL : ∀ c ∈ C, c ∈ Lat (ellT Γ.T.L Γ.T.mT) (piSide (S := Γ.T) (Γ.S.mM + 1) Γ.n))
    (hXX : Γ.X = Γ.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Γ.T) (Γ.S.mM + 1) Γ.n) c)
    {C' : Set (Tor (ellT Γ.T'.L Γ.T'.mT))}
    (hC'L : ∀ c' ∈ C', c' ∈ Lat (ellT Γ.T'.L Γ.T'.mT) (piSide (S := Γ.T') (Γ.S.mM + 1) Γ.n))
    (hX' : Γ.τ.map '' Γ.X = Γ.T'.ef ⁻¹' ⋃ c' ∈ C', cell (piSide (S := Γ.T') (Γ.S.mM + 1) Γ.n) c')
    {X : Set (Tor (ellT Γ.S.L Γ.S.mT))} (hXC : X = ⋃ c ∈ C, cell (piSide (S := Γ.T) (Γ.S.mM + 1) Γ.n) c)
    {X' : Set (Tor (ellT Γ.S'.L Γ.S'.mT))} (hXC' : X' = ⋃ c' ∈ C', cell (piSide (S := Γ.T') (Γ.S.mM + 1) Γ.n) c')
    {U : Config N (SequenceAverages.N0 Γ.T)} {U' : Config N (SequenceAverages.N0 Γ.T')}
    (hUU : ∀ x ∈ Γ.X, ∀ μ, U' (Γ.τ.σ μ) (Γ.τ.map x) = U μ x) :
    ∑ c' ∈ Finset.univ.filter (fun c' : Fin 4 × Site (nn (hS Γ.S') Γ.S'.mT Γ.S'.k (Γ.n + 1)) =>
        Xc Γ.S' Γ.n (RetainedGauge.levelPoint Γ.S' (Γ.n + 1) c'.2) = X'),
      JacF.zJ hG (Vq (hS Γ.S') Γ.S'.mT Γ.S'.k U' Γ.n) (RetainedUnit.cm (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n c') c'.1
        (hS Γ.S') =
    ∑ c ∈ Finset.univ.filter (fun c : Fin 4 × Site (nn (hS Γ.S) Γ.S.mT Γ.S.k (Γ.n + 1)) =>
        Xc Γ.S Γ.n (RetainedGauge.levelPoint Γ.S (Γ.n + 1) c.2) = X),
      JacF.zJ hG (Vq (hS Γ.S) Γ.S.mT Γ.S.k U Γ.n) (RetainedUnit.cm (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c) c.1 (hS Γ.S) := by
  have hnk : Γ.n + 1 ≤ Γ.S.k := Γ.hjk
  have hnk' : Γ.n + 1 ≤ Γ.S'.k := by rw [Γ.hk]; exact Γ.hjk
  have hmnS : Γ.S.mM + 1 + Γ.n ≤ Γ.S.mT + Γ.S.k := hmn
  have hmnS' : Γ.S'.mM + 1 + Γ.n ≤ Γ.S'.mT + Γ.S'.k := by rw [hMM]; exact hmn'
  have hRle : Γ.S.L ^ (Γ.S.mM + Γ.n) ≤ Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) := Nat.pow_le_pow_right Γ.S.Lpos (by omega)
  have hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((Γ.S.L ^ (Γ.S.mM + Γ.n) : ℕ) : ℤ)) →
      (∀ i, 2 * |v i| < (SequenceAverages.N0 Γ.T : ℤ)) ∧ (∀ i, 2 * |v i| < (SequenceAverages.N0 Γ.T' : ℤ)) := by
    intro v hvb
    have hN6 : ((6 * Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) : ℕ) : ℤ) ≤ (SequenceAverages.N0 Γ.T : ℤ) := by exact_mod_cast hN
    have hN6' : ((6 * Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) : ℕ) : ℤ) ≤ (SequenceAverages.N0 Γ.T' : ℤ) := by
      exact_mod_cast hN'
    have hRz : ((Γ.S.L ^ (Γ.S.mM + Γ.n) : ℕ) : ℤ) ≤ ((Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) : ℕ) : ℤ) := by
      exact_mod_cast hRle
    have hP : ((1 : ℕ) : ℤ) ≤ ((Γ.S.L ^ (Γ.S.mM + 1 + Γ.n) : ℕ) : ℤ) := by
      exact_mod_cast Nat.one_le_pow _ _ Γ.S.Lpos
    push_cast at hN6 hN6' hRz hP
    exact ⟨fun i => by have := hvb i; push_cast at this; omega, fun i => by have := hvb i; push_cast at this; omega⟩
  -- the point of a site of `T^{(n+1)}` is that of the fine site of its first end
  have hlev : ∀ y : Site (nn (hS Γ.S) Γ.S.mT Γ.S.k (Γ.n + 1)), RetainedGauge.levelPoint Γ.S (Γ.n + 1) y =
      Γ.S.ef (upN (hS Γ.S) Γ.S.mT Γ.S.k Γ.n (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n y)) := fun y =>
    levelPoint_eq_ef Γ.S hnk y
  have hlev' : ∀ y : Site (nn (hS Γ.S') Γ.S'.mT Γ.S'.k (Γ.n + 1)), RetainedGauge.levelPoint Γ.S' (Γ.n + 1) y =
      Γ.S'.ef (upN (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n y)) := fun y =>
    levelPoint_eq_ef Γ.S' hnk' y
  -- a fine site lies in its own `X_c`
  have hself : ∀ x₀ : Site (SequenceAverages.N0 Γ.S), Γ.S.ef x₀ ∈ Xc Γ.S Γ.n (Γ.S.ef x₀) := fun x₀ => by
    have h := ofs_mem_Xc hmnS x₀ (v := 0) (fun i => by simp)
    rwa [LatticePaths.ofs_zero] at h
  have hself' : ∀ x₀ : Site (SequenceAverages.N0 Γ.S'), Γ.S'.ef x₀ ∈ Xc Γ.S' Γ.n (Γ.S'.ef x₀) := fun x₀ => by
    have h := ofs_mem_Xc hmnS' x₀ (v := 0) (fun i => by simp)
    rwa [LatticePaths.ofs_zero] at h
  have hXmem : ∀ z, Γ.S.ef z ∈ X → z ∈ Γ.X := fun z hz => by
    rw [hXX]; rw [hXC] at hz; exact hz
  -- the first end of a bond of the first sum lies in `X`, and so does the box about it
  have hfirst : ∀ c : Fin 4 × Site (nn (hS Γ.S) Γ.S.mT Γ.S.k (Γ.n + 1)),
      Xc Γ.S Γ.n (RetainedGauge.levelPoint Γ.S (Γ.n + 1) c.2) = X →
      upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2) ∈ Γ.X ∧
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((Γ.S.L ^ (Γ.S.mM + Γ.n) : ℕ) : ℤ)) →
        ofs (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2)) v ∈ Γ.X := by
    intro c hc
    rw [hlev] at hc
    refine ⟨hXmem _ ?_, fun v hvb => hXmem _ ?_⟩
    · rw [← hc]; exact hself _
    · rw [← hc]; exact ofs_mem_Xc hmnS _ hvb
  have hXc_iff := fun x₀ (hx₀ : x₀ ∈ Γ.X) =>
    WGrid.Xc_map_iff Γ hMM hmn hmn' hv hN hN' hCL hXX hC'L hX' hx₀
  symm
  refine Finset.sum_bij (fun c _ => WGrid.bondMap Γ c) (fun c hc => ?_) (fun c₁ h₁ c₂ h₂ he => ?_)
    (fun c' hc' => ?_) (fun c hc => ?_)
  · -- the image bond
    have hc0 := (Finset.mem_filter.1 hc).2
    obtain ⟨hx₀, -⟩ := hfirst c hc0
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have e : upN (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c.2)) =
        Γ.τ.map (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c.2)) := Γ.upN_τn hx₀
    rw [hlev', WGrid.up_bondMap Γ c hx₀, e, hXC']
    refine (hXc_iff _ hx₀).2 ?_
    rw [← hXC, ← hc0, hlev]
    rfl
  · -- injectivity
    have hx₁ := (hfirst c₁ (Finset.mem_filter.1 h₁).2).1
    have hx₂ := (hfirst c₂ (Finset.mem_filter.1 h₂).2).1
    have e1 : c₁.1 = c₂.1 := Γ.τ.σ.injective (by have := congrArg Prod.fst he; exact this)
    have e2 : Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c₁.2) = Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c₂.2) := by
      rw [← WGrid.up_bondMap Γ c₁ hx₁, ← WGrid.up_bondMap Γ c₂ hx₂, he]
    have e3 := congrArg (upN (hS Γ.T') Γ.T'.mT Γ.T'.k Γ.n) e2
    have f1 : upN (hS Γ.T') Γ.T'.mT Γ.T'.k Γ.n (Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c₁.2)) =
        Γ.τ.map (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c₁.2)) := Γ.upN_τn hx₁
    have f2 : upN (hS Γ.T') Γ.T'.mT Γ.T'.k Γ.n (Γ.τn (up (hS Γ.S) Γ.S.mT Γ.S.k Γ.n c₂.2)) =
        Γ.τ.map (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n c₂.2)) := Γ.upN_τn hx₂
    rw [f1, f2] at e3
    have e4 := upN_inj Γ.n_le_kT (Γ.τ.injOn hx₁ hx₂ e3)
    exact Prod.ext e1 (up_injective _ _ _ _ Γ.hn e4)
  · -- surjectivity
    have hc0 := (Finset.mem_filter.1 hc').2
    have hin : upN (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n c'.2) ∈ Γ.τ.map '' Γ.X := by
      rw [hX']
      have h1 := hself' (upN (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n c'.2))
      have hX0 : Xc Γ.S' Γ.n (Γ.S'.ef (upN (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n (up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n c'.2))) =
          X' := by rw [← hlev']; exact hc0
      rw [hX0, hXC'] at h1
      exact h1
    obtain ⟨x₀, hx₀, hx₀e⟩ := hin
    obtain ⟨h1, h2, h3⟩ := Γ.dvd_sides
    have hLL : Γ.T'.L = Γ.T.L := Γ.hL
    have hlat : Blocks.InLat Γ.T.L Γ.n x₀ := by
      refine Γ.τ.inLat_of_map rfl h1 h2 h3 hLL hx₀ ?_
      rw [hx₀e, upN_eq_upTo, ← RetainedUnit.ups_eq_upTo]
      exact RetainedUnit.inLat_ups Γ.T' Γ.n_le_kT' _
    obtain ⟨u, hu⟩ : ∃ u, u = crd Γ.T Γ.n (Γ.T.ef x₀) := ⟨_, rfl⟩
    have hux : upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n u = x₀ := by rw [hu]; exact upN_crd Γ.T Γ.n Γ.n_le_kT x₀ hlat
    have hτu : Γ.τn u = up (hS Γ.S') Γ.S'.mT Γ.S'.k Γ.n c'.2 := by
      refine upN_inj Γ.n_le_kT' ?_
      rw [Γ.upN_τn (hux ▸ hx₀), hux]
      exact hx₀e
    obtain ⟨y, hy⟩ := (Γ.range_up_corr (hux ▸ hx₀)).2 ⟨c'.2, hτu.symm⟩
    have hyx : upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n y) = x₀ := by rw [hy, hux]
    refine ⟨(Γ.τ.σ.symm c'.1, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hlev]
      show Xc Γ.S Γ.n (Γ.S.ef (upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n y))) = X
      rw [hyx, hXC]
      refine (hXc_iff _ hx₀).1 ?_
      rw [hx₀e, ← hlev', hc0, hXC']
    · have hx₀' : upN (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (up (hS Γ.T) Γ.T.mT Γ.T.k Γ.n (Γ.τ.σ.symm c'.1, y).2) ∈ Γ.X := hyx ▸ hx₀
      refine Prod.ext (Γ.τ.σ.apply_symm_apply _) (up_injective _ _ _ _ (by rw [Γ.hk]; exact Γ.hn) ?_)
      rw [WGrid.up_bondMap Γ (Γ.τ.σ.symm c'.1, y) hx₀', ← hτu]
      exact congrArg Γ.τn hy
  · -- the terms
    obtain ⟨hx₀, hball⟩ := hfirst c (Finset.mem_filter.1 hc).2
    exact (WGrid.zJ_bondMap Γ hG hMw7 c hx₀ hball hsm hUU).symm

end WGrid

end PairTerms
end CoreLean
