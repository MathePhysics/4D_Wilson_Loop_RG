module

public import CoreLean.LAIII11
public import CoreLean.LAIII2
public import CoreLean.LAIII12
public import CoreLean.LAIII13

@[expose] public section

/-! # `prop:localised-action`(iii): the sum over the terms treated directly

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "The domain `X`
contains at most `(M + 1)⁴#(X)` points `z` […]. We choose for each `X` a cube `𝗄` of `π_j` in `X ∩ Ω_{i_X}`, and sum first
over the domains with a given cube, by `eq:domain-sum` with the rate `κ/10`, and then over the cubes `𝗄` of `π_j` in `Y`
[…], of which there are at most `#(Y)L^{4(n−j)}`. […] With `p ≔ i − j` and `m ≔ n − i` the double sum is at most the
product of `Σ_{m ⩾ −1}L^{4m}ω_M^{max{0,m−1}} ⩽ 4L⁸` […] and of `Σ_{p ⩾ 0}L^{4p}ϑ_p ⩽ (N_t + 3)L^{4N_t+8} + C(κ)`."

`sum_triples_le`: for the terms `(j, X, z)` of a finite set treated directly with `X̂ ⊂ Y`, and numbers `f(τ) ⩾ 0` with
`f(j, X, z) ⩽ A#(X)ω^{n−i_X−1}e^{−κd_j(X)}e^{−(κ_p−1)#(Y∖X̂)}` (the bound of the terms of the constituents `(τ, □)` summed
over the at most `C_𝒢#(X)` indices `□`, `A` containing `C_𝒢`), `Σ_τ f(τ) ⩽ A(M + 1)⁴2^{18}e^{2⁹}C_dom·16·3L⁴Θe^{−⅘κd_n(Y)}`
with `Θ = (N_t + 3)L^{4(N_t+2)} + e^{κ/10}·240L^{15}(40/κ)⁵`. The terms are grouped by their scale `j` and domain `X`
(`sum_fiberwise_of_maps_to`), the points `z` counted by `card_points_domain_le`, the exponents bounded by
`exp_algebra_triple` (`d_n(Y) ⩽ d_j(X) + 18#(Y∖X̂)`: `linearSize_hat_le`, `linearSize_le_hat_add`; `#(X) ⩽ 2⁸(2 + d_j(X))`,
`#(X̂) ⩽ #(X)`) and `theta_bound`, the domains summed by `sum_domains_split_le` and the scales by `double_sum_le`,
`scale_sum_le`, `theta_sum_le`; finally `#(Y)e^{−#(Y)} ⩽ 1`.
* `IsDirectIn`, `sum_triples_le`. -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices DomainGrid SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- A term treated directly whose union `X̂` lies in `Y`. -/
def IsDirectIn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (OD : RetainedSmallField.OldTermData S n)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) : RetainedSmallField.OldTerm S → Prop
  | .triple j X z => ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) ∧ hatCells S n mw hmw' hC hmn X ⊆ Y
  | .pair _ _ => False

/-- The base point of a term. -/
def OldTerm.basePt : RetainedSmallField.OldTerm S → Tor (ellT S.L S.mT)
  | .triple _ _ z => z
  | .pair _ _ => 0

/-- The weight `Θ` of the sums over the scales. -/
abbrev ThetaC (Nt : ℕ) (κ L : ℝ) : ℝ := (Nt + 3) * L ^ (4 * (Nt + 2)) + Real.exp (κ / 10) * (240 * L ^ 15 / (κ / 40) ^ 5)

/-- **The sums over the scales**: `Σ_{j ⩽ n}(L^{n−j} + 1)⁴Σ_{j ⩽ i ⩽ n}ω^{n−i−1}ϑ_{i−j} ⩽ 16·3L⁴Θ`. -/
theorem scales_sum_le {L ω κ : ℝ} (hL : 2 ≤ L) (hω : 0 ≤ ω) (hLω : L ^ 4 * ω ≤ 1 / 2) (hκ : 0 < κ) (Nt n : ℕ) :
    ∑ j ∈ range (n + 1), ((L ^ (n - j) + 1) ^ 4 : ℝ) *
      ∑ i ∈ range (n + 1), (if j ≤ i then ω ^ (n - i - 1) * thetaW Nt κ L (i - j) else 0) ≤
      16 * (3 * L ^ 4) * ThetaC Nt κ L := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hθ0 : ∀ p, 0 ≤ thetaW Nt κ L p := fun p => by
    unfold thetaW; split_ifs <;> positivity
  have hpow : ∀ j, ((L ^ (n - j) + 1) ^ 4 : ℝ) ≤ 16 * L ^ (4 * (n - j)) := fun j => by
    have h1 : (1 : ℝ) ≤ L ^ (n - j) := one_le_pow₀ hL1
    have h2 : (L ^ (n - j) + 1) ^ 4 ≤ (2 * L ^ (n - j)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    calc (L ^ (n - j) + 1) ^ 4 ≤ (2 * L ^ (n - j)) ^ 4 := h2
      _ = 16 * L ^ (4 * (n - j)) := by rw [mul_pow, ← pow_mul, mul_comm (n - j) 4]; norm_num
  have hinner : ∀ j, 0 ≤ ∑ i ∈ range (n + 1), (if j ≤ i then ω ^ (n - i - 1) * thetaW Nt κ L (i - j) else 0) :=
    fun j => Finset.sum_nonneg fun i _ => by split_ifs <;> [exact mul_nonneg (pow_nonneg hω _) (hθ0 _); exact le_rfl]
  calc ∑ j ∈ range (n + 1), ((L ^ (n - j) + 1) ^ 4 : ℝ) *
        ∑ i ∈ range (n + 1), (if j ≤ i then ω ^ (n - i - 1) * thetaW Nt κ L (i - j) else 0)
      ≤ ∑ j ∈ range (n + 1), 16 * L ^ (4 * (n - j)) *
        ∑ i ∈ range (n + 1), (if j ≤ i then ω ^ (n - i - 1) * thetaW Nt κ L (i - j) else 0) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpow j) (hinner j)
    _ = 16 * ∑ j ∈ range (n + 1), ∑ i ∈ (range (n + 1)).filter (fun i => j ≤ i),
        (L ^ (4 * (n - i)) * ω ^ (n - i - 1)) * (L ^ (4 * (i - j)) * thetaW Nt κ L (i - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        split_ifs with hji
        · have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have e : 4 * (n - j) = 4 * (n - i) + 4 * (i - j) := by omega
          rw [e, pow_add]; ring
        · simp
    _ ≤ 16 * ((∑ m ∈ range (n + 1), L ^ (4 * m) * ω ^ (m - 1)) *
        ∑ p ∈ range (n + 1), L ^ (4 * p) * thetaW Nt κ L p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact double_sum_le n (a := fun m => L ^ (4 * m) * ω ^ (m - 1)) (b := fun p => L ^ (4 * p) * thetaW Nt κ L p)
          (fun m => mul_nonneg (pow_nonneg hL0 _) (pow_nonneg hω _)) (fun p => mul_nonneg (pow_nonneg hL0 _) (hθ0 _))
    _ ≤ 16 * ((3 * L ^ 4) * ThetaC Nt κ L) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 := scale_sum_le hL1 hω hLω 1 (n + 1)
        have h2 := theta_sum_le hL hκ Nt (n + 1)
        have h1' : ∑ m ∈ range (n + 1), L ^ (4 * m) * ω ^ (m - 1) ≤ 3 * L ^ 4 := by
          have e : ((1 : ℕ) : ℝ) + 2 = 3 := by norm_num
          rw [e, show 4 * 1 = 4 from rfl] at h1; exact h1
        exact mul_le_mul h1' h2 (Finset.sum_nonneg fun p _ => mul_nonneg (pow_nonneg hL0 _) (hθ0 _)) (by positivity)
    _ = 16 * (3 * L ^ 4) * ThetaC Nt κ L := by ring

/-- **The sum over the terms treated directly** (see the module documentation). -/
theorem sum_triples_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R)
    (OD : RetainedSmallField.OldTermData S n) (T₀ : Finset (RetainedSmallField.OldTerm S))
    (hT₀ : ∀ τ ∈ T₀, τ.Mem OD)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    {κ κp ω A : ℝ} (hκ : 0 < κ) (hκp : 15 * κ + 1 ≤ κp - 1) (hκ20 : 2 + 2 ^ 8 ≤ κ / 20)
    (hκd : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10) (hω : 0 ≤ ω) (hLω : (S.L : ℝ) ^ 4 * ω ≤ 1 / 2) (hA : 0 ≤ A)
    (iX : Set (Tor (ellT S.L S.mT)) → ℕ)
    (hiX : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T₀ →
      j ≤ iX X ∧ iX X ≤ n ∧ ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ S.ef x ∈ S.Ω (iX X))
    (f : RetainedSmallField.OldTerm S → ℝ) (hf0 : ∀ τ, 0 ≤ f τ)
    (hf : ∀ j (hjk : j ≤ S.k) X z, RetainedSmallField.OldTerm.triple j X z ∈ T₀ →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → hatCells S n mw hmw' hC hmn X ⊆ Y →
      f (.triple j X z) ≤ A * ((cubesIn (RetainedSmallField.scale_period S hjk) X).card : ℝ) * ω ^ (n - iX X - 1) *
        Real.exp (-(κ * RetainedSmallField.linearSize S j X)) *
        Real.exp (-((κp - 1) * ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ)))) :
    ∑ τ ∈ T₀.filter (IsDirectIn S n mw hmw' hC hmn OD Y), f τ ≤
      A * ((S.L ^ S.mM + 1) ^ 4 : ℕ) * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
        (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  have hnk : n ≤ S.k := by omega
  set T' := T₀.filter (IsDirectIn S n mw hmw' hC hmn OD Y) with hT'
  set D := RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) with hD
  set M4 : ℝ := (((S.L ^ S.mM + 1) ^ 4 : ℕ) : ℝ) with hM4
  set K₀ := A * M4 * (2 ^ 18 * Real.exp (2 ^ 9)) * Real.exp (-(4 / 5 * κ * D)) * Real.exp (-(Y.card : ℝ)) with hK₀
  set g : ℕ → ℕ → ℝ := fun j i => if j ≤ i then ω ^ (n - i - 1) * thetaW OD.Nt κ S.L (i - j) else 0 with hg
  have hθ0 : ∀ p, 0 ≤ thetaW OD.Nt κ S.L p := fun p => by unfold thetaW; split_ifs <;> positivity
  have hg0 : ∀ j i, 0 ≤ g j i := fun j i => by
    simp only [hg]; split_ifs <;> [exact mul_nonneg (pow_nonneg hω _) (hθ0 _); exact le_rfl]
  have hK₀0 : 0 ≤ K₀ := by positivity
  -- the elements of `T'` are triples
  have hmemT' : ∀ τ ∈ T', ∃ j X z, τ = .triple j X z ∧ .triple j X z ∈ T₀ ∧
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) ∧ hatCells S n mw hmw' hC hmn X ⊆ Y := by
    intro τ hτ
    obtain ⟨hτ0, hτd⟩ := Finset.mem_filter.1 hτ
    rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
    · exact ⟨j, X, z, rfl, hτ0, hτd.1, hτd.2⟩
    · exact absurd hτd (by simp [IsDirectIn])
  -- the bound of one domain
  have hdomain : ∀ j (hjk : j ≤ S.k) X z, RetainedSmallField.OldTerm.triple j X z ∈ T' →
      M4 * ((cubesIn (RetainedSmallField.scale_period S hjk) X).card : ℝ) *
        (A * ((cubesIn (RetainedSmallField.scale_period S hjk) X).card : ℝ) *
          ω ^ (n - iX X - 1) * Real.exp (-(κ * RetainedSmallField.linearSize S j X)) *
          Real.exp (-((κp - 1) * ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ)))) ≤
        K₀ * g j (iX X) * Real.exp (-(κ / 10) * RetainedSmallField.linearSize S j X) := by
    intro j hjk X z hτ
    obtain ⟨j', X', z', he, hmem, hnot, hsub⟩ := hmemT' _ hτ
    simp only [RetainedSmallField.OldTerm.triple.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hτm := hT₀ _ hmem
    obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := hT₀ _ hmem
    obtain ⟨hjiX, hiXn, x, hxX, hxΩ⟩ := hiX _ _ _ hmem
    have hne : X.Nonempty := ⟨z, hzX⟩
    -- the facts of the exponents
    set d := RetainedSmallField.linearSize S j X with hd
    set c : ℝ := ((cubesIn (RetainedSmallField.scale_period S hjk) X).card : ℝ) with hc
    set ch : ℝ := ((hatCells S n mw hmw' hC hmn X).card : ℝ) with hch
    set R : ℝ := ((Y \ hatCells S n mw hmw' hC hmn X).card : ℝ) with hRd
    have hd0 : 0 ≤ d := by
      rw [hd, RetainedSmallField.linearSize_eq_size S hjk]; exact size_nonneg (RetainedSmallField.gridSide_pos S S.mM j) _
    have hR0 : 0 ≤ R := Nat.cast_nonneg _
    have hDd : D ≤ d + 18 * R := by
      have h1 := linearSize_le_hat_add S n mw hmw' hC hmn hjn hnk hXl hne hYL hYd hsub
      have h2 := linearSize_hat_le S n mw hmw' hC hmn hjn hnk hXl hne
      linarith
    have hcd : c ≤ 2 ^ 8 * (2 + d) := card_cubes_le_exp S hjk hXl hne
    have hchc : ch ≤ c := by
      have h := card_hat_le S n mw hmw' hC hmn hjn hnk hXl
      rw [hch, hc]; exact_mod_cast h
    have hYc : (Y.card : ℝ) = ch + R := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [hch, hRd]; exact_mod_cast this.symm.trans (add_comm _ _)
    have hE := exp_algebra_triple hκ.le hκp hκ20 hd0 hR0 hDd (Nat.cast_nonneg _) hcd hchc hYc
    have hθ := RetainedSmallField.theta_bound S hn hR OD hτm hnot hiXn hxX hxΩ hκ.le
    have hgj : g j (iX X) = ω ^ (n - iX X - 1) * thetaW OD.Nt κ S.L (iX X - j) := by simp only [hg, if_pos hjiX]
    rw [hgj]
    have hω0 : 0 ≤ ω ^ (n - iX X - 1) := pow_nonneg hω _
    calc M4 * c * (A * c * ω ^ (n - iX X - 1) * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R)))
        = A * M4 * ω ^ (n - iX X - 1) * (c ^ 2 * Real.exp (-(κ * d)) * Real.exp (-((κp - 1) * R))) := by ring
      _ ≤ A * M4 * ω ^ (n - iX X - 1) * (2 ^ 18 * Real.exp (2 ^ 9) * Real.exp (-(4 / 5 * κ * D)) *
            Real.exp (-(Y.card : ℝ)) * Real.exp (-(κ / 10 * d)) * Real.exp (-(κ / 20 * d))) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ A * M4 * ω ^ (n - iX X - 1) * (2 ^ 18 * Real.exp (2 ^ 9) * Real.exp (-(4 / 5 * κ * D)) *
            Real.exp (-(Y.card : ℝ)) * Real.exp (-(κ / 10 * d)) * thetaW OD.Nt κ S.L (iX X - j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ (by positivity)) (by positivity)
      _ = K₀ * (ω ^ (n - iX X - 1) * thetaW OD.Nt κ S.L (iX X - j)) * Real.exp (-(κ / 10) * d) := by
          rw [hK₀, show -(κ / 10) * d = -(κ / 10 * d) by ring]; ring
  -- the terms grouped by their scales and domains
  have hscale : ∀ τ ∈ T', τ.scale ∈ range (n + 1) := fun τ hτ => by
    obtain ⟨j, X, z, rfl, hmem, -, -⟩ := hmemT' τ hτ
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (RetainedSmallField.OldTerm.scale_mem (hT₀ _ hmem)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hscale]
  have hstep : ∀ j ∈ range (n + 1), ∑ τ ∈ T'.filter (fun τ => τ.scale = j), f τ ≤
      K₀ * (((Y.card * (S.L ^ (n - j) + 1) ^ 4 : ℕ) : ℝ) * Cdom * ∑ i ∈ range (n + 1), g j i) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hjk : j ≤ S.k := le_trans hjn hnk
    set Tj := T'.filter (fun τ => τ.scale = j) with hTj
    have hset : ∀ τ ∈ Tj, τ.set ∈ Tj.image RetainedSmallField.OldTerm.set := fun τ hτ => Finset.mem_image_of_mem _ hτ
    rw [← Finset.sum_fiberwise_of_maps_to hset]
    -- the fibres
    have hfib : ∀ X ∈ Tj.image RetainedSmallField.OldTerm.set,
        ∑ τ ∈ Tj.filter (fun τ => τ.set = X), f τ ≤ K₀ * g j (iX X) *
          Real.exp (-(κ / 10) * RetainedSmallField.linearSize S j X) := by
      intro X hX
      obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨hτ₀T', hτ₀j⟩ := Finset.mem_filter.1 hτ₀
      obtain ⟨j₀, X₀, z₀, rfl, hmem₀, hnot₀, hsub₀⟩ := hmemT' _ hτ₀T'
      simp only [RetainedSmallField.OldTerm.scale] at hτ₀j
      subst hτ₀j
      obtain ⟨-, -, -, hXl, -, -⟩ := hT₀ _ hmem₀
      set G := A * ((cubesIn (RetainedSmallField.scale_period S hjk) X₀).card : ℝ) * ω ^ (n - iX X₀ - 1) *
        Real.exp (-(κ * RetainedSmallField.linearSize S j₀ X₀)) *
        Real.exp (-((κp - 1) * ((Y \ hatCells S n mw hmw' hC hmn X₀).card : ℝ))) with hG
      set F := Tj.filter (fun τ => τ.set = (RetainedSmallField.OldTerm.triple j₀ X₀ z₀).set) with hF
      -- the elements of the fibre are the triples `(j, X, z)`
      have hFm : ∀ τ ∈ F, ∃ z, τ = .triple j₀ X₀ z ∧ .triple j₀ X₀ z ∈ T₀ ∧
          ¬ RetainedSmallField.TreatedByBox S OD (.triple j₀ X₀ z) := by
        intro τ hτ
        obtain ⟨hτj, hτX⟩ := Finset.mem_filter.1 hτ
        obtain ⟨hτT', hτs⟩ := Finset.mem_filter.1 hτj
        obtain ⟨j', X', z', rfl, hm, hn', -⟩ := hmemT' _ hτT'
        simp only [RetainedSmallField.OldTerm.scale, RetainedSmallField.OldTerm.set] at hτs hτX
        subst hτs; subst hτX
        exact ⟨z', rfl, hm, hn'⟩
      have hFb : ∀ τ ∈ F, f τ ≤ G := fun τ hτ => by
        obtain ⟨z, rfl, hm, hn'⟩ := hFm τ hτ
        exact hf j₀ hjk X₀ z hm hn' hsub₀
      have hFcard : (F.card : ℝ) ≤ ((cubesIn (RetainedSmallField.scale_period S hjk) X₀).card : ℝ) *
          (((S.L ^ S.mM + 1) ^ 4 : ℕ) : ℝ) := by
        have hinj : Set.InjOn (OldTerm.basePt S) F := fun τ hτ τ' hτ' e => by
          obtain ⟨z, rfl, -, -⟩ := hFm τ hτ
          obtain ⟨z', rfl, -, -⟩ := hFm τ' hτ'
          simp only [OldTerm.basePt] at e
          rw [e]
        have h1 := card_points_domain_le S hjk hXl (F.image (OldTerm.basePt S)) fun w hw => by
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hw
          obtain ⟨z, rfl, hm, -⟩ := hFm τ hτ
          obtain ⟨-, -, hzZ, -, hzX, -⟩ := hT₀ _ hm
          exact ⟨(OD.Zs_sub j₀ hzZ).1, hzX⟩
        rw [Finset.card_image_of_injOn hinj] at h1
        exact_mod_cast h1
      have hG0 : 0 ≤ G := by positivity
      calc ∑ τ ∈ F, f τ ≤ ∑ _τ ∈ F, G := Finset.sum_le_sum hFb
        _ = (F.card : ℝ) * G := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((cubesIn (RetainedSmallField.scale_period S hjk) X₀).card : ℝ) * (((S.L ^ S.mM + 1) ^ 4 : ℕ) : ℝ) * G :=
          mul_le_mul_of_nonneg_right hFcard hG0
        _ = M4 * ((cubesIn (RetainedSmallField.scale_period S hjk) X₀).card : ℝ) * G := by rw [hM4]; ring
        _ ≤ K₀ * g j₀ (iX X₀) * Real.exp (-(κ / 10) * RetainedSmallField.linearSize S j₀ X₀) :=
          hdomain j₀ hjk X₀ z₀ hτ₀T'
    -- the domains
    have hDX : ∀ X ∈ Tj.image RetainedSmallField.OldTerm.set, RetainedSmallField.IsLocDomain S j X ∧ X.Nonempty ∧
        X ⊆ centreYc S n mw hmw' hC Y := by
      intro X hX
      obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨hτ₀T', hτ₀j⟩ := Finset.mem_filter.1 hτ₀
      obtain ⟨j₀, X₀, z₀, rfl, hmem₀, -, hsub₀⟩ := hmemT' _ hτ₀T'
      simp only [RetainedSmallField.OldTerm.scale] at hτ₀j
      subst hτ₀j
      obtain ⟨-, -, -, hXl, hzX, -⟩ := hT₀ _ hmem₀
      refine ⟨hXl, ⟨z₀, hzX⟩, fun y hy => ?_⟩
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXl.isCubeUnion hy)
      exact mem_iUnion₂.2 ⟨c, hsub₀ hc, hyc⟩
    have hιn : ∀ X ∈ Tj.image RetainedSmallField.OldTerm.set, iX X ≤ n := by
      intro X hX
      obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨hτ₀T', -⟩ := Finset.mem_filter.1 hτ₀
      obtain ⟨j₀, X₀, z₀, rfl, hmem₀, -, -⟩ := hmemT' _ hτ₀T'
      exact (hiX _ _ _ hmem₀).2.1
    have hsum := sum_domains_split_le S n mw hmw' hC hjn hnk hκd Y _ hDX iX hιn (g j) (hg0 j)
    calc ∑ X ∈ Tj.image RetainedSmallField.OldTerm.set, ∑ τ ∈ Tj.filter (fun τ => τ.set = X), f τ
        ≤ ∑ X ∈ Tj.image RetainedSmallField.OldTerm.set,
            K₀ * (g j (iX X) * Real.exp (-(κ / 10) * RetainedSmallField.linearSize S j X)) :=
          Finset.sum_le_sum fun X hX => (hfib X hX).trans (le_of_eq (by ring))
      _ = K₀ * ∑ X ∈ Tj.image RetainedSmallField.OldTerm.set,
            g j (iX X) * Real.exp (-(κ / 10) * RetainedSmallField.linearSize S j X) := by rw [Finset.mul_sum]
      _ ≤ K₀ * (((Y.card * (S.L ^ (n - j) + 1) ^ 4 : ℕ) : ℝ) * Cdom * ∑ i ∈ range (n + 1), g j i) :=
          mul_le_mul_of_nonneg_left hsum hK₀0
  -- the sum over the scales
  have hL2 : (2 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 2 ≤ S.L)
  have hscales := scales_sum_le hL2 hω hLω hκ OD.Nt n
  have hCdom : (0 : ℝ) ≤ Cdom := by unfold Cdom; positivity
  have hYe : (Y.card : ℝ) * Real.exp (-(Y.card : ℝ)) ≤ 1 := mul_exp_neg_le_one _
  calc ∑ j ∈ range (n + 1), ∑ τ ∈ T'.filter (fun τ => τ.scale = j), f τ
      ≤ ∑ j ∈ range (n + 1), K₀ * (((Y.card * (S.L ^ (n - j) + 1) ^ 4 : ℕ) : ℝ) * Cdom *
          ∑ i ∈ range (n + 1), g j i) := Finset.sum_le_sum hstep
    _ = K₀ * (Y.card : ℝ) * Cdom * ∑ j ∈ range (n + 1), (((S.L : ℝ) ^ (n - j) + 1) ^ 4 : ℝ) *
          ∑ i ∈ range (n + 1), (if j ≤ i then ω ^ (n - i - 1) * thetaW OD.Nt κ S.L (i - j) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hg]
        push_cast
        ring
    _ ≤ K₀ * (Y.card : ℝ) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) :=
        mul_le_mul_of_nonneg_left hscales (by positivity)
    _ = A * M4 * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) *
          Real.exp (-(4 / 5 * κ * D)) * ((Y.card : ℝ) * Real.exp (-(Y.card : ℝ))) := by rw [hK₀]; ring
    _ ≤ A * M4 * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) *
          Real.exp (-(4 / 5 * κ * D)) * 1 := by
        refine mul_le_mul_of_nonneg_left hYe ?_
        have hΘ : 0 ≤ ThetaC OD.Nt κ S.L := by unfold ThetaC; positivity
        positivity
    _ = _ := by rw [mul_one]


end RetainedUnit
end CoreLean
