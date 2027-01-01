module

public import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.TwoLatticeCurrent

/-!
# Extending the local data for change of base

## Main statements

* `exists_isGField_eqOnBondsIn` and `exists_real_form_eqOnBondsIn` extend the field by the
  identity and the move by zero. The pointwise bound on the move gives a global norm bound.
* `gradU_congr_of_plaqIn` gives locality in both arguments of the covariant gradient.
* `ChangeOfBase.exists_data_of_local` supplies the data of change of base from hypotheses
  on the bonds and plaquettes of the fine set.

## Implementation notes

The fine index for scale `j` is `j + 1`. The set `X` can be any fine set containing the
six-block boxes about the sites of `S`. The extension need not control a difference across
the boundary of `X`. The divergence form and its second entry are kept unchanged.

## References

Supplement `lem:change-of-base`, `lem:regular-real-points` and `eq:regular-conditions`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePaths LatticeKappa MultiscaleAverages RelativeAverage Transports

variable {N n : ℕ} {G : GaugeGroup N}

section Bonds

variable [NeZero n] {X : Finset (Site n)}

/-- The gauge field in Supplement `lem:change-of-base` may be given just on the bonds
of `X`. Extend by the identity, including on bonds with just one endpoint in `X`. -/
theorem exists_isGField_eqOnBondsIn {U : Config N n}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier) :
    ∃ V : Config N n, IsGField G V ∧ EqOnBondsIn X V U ∧
      ∀ b : Fin 4 × Site n, b ∉ bondsIn X → V b.1 b.2 = 1 := by
  let W : SupportField G X := fun b ↦ ⟨U b.1.1 b.1.2, hU b.1 b.2⟩
  refine ⟨(W.extend 1).toConfig, (W.extend 1).isGField_toConfig, ?_, ?_⟩
  · intro b hb
    rw [GField.toConfig_apply, W.extend_of_mem 1 hb]
  · intro b hb
    rw [GField.toConfig_apply, W.extend_of_notMem 1 hb]
    rfl

/-- Zero extension turns the local move bound of Supplement `lem:change-of-base`
into the same bound in the global norm. The unit `r` can be any positive spacing. -/
theorem exists_real_form_eqOnBondsIn {A : Form1 N n} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hA : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lie ∧ r * ‖A b.1 b.2‖ ≤ ρ) :
    ∃ B : Form1 N n, (∀ μ x, B μ x ∈ G.lie) ∧ r * ‖B‖ ≤ ρ ∧ EqOnBondsIn X B A ∧
      ∀ b : Fin 4 × Site n, b ∉ bondsIn X → B b.1 b.2 = 0 := by
  refine ⟨restrictF A (· ∈ X), ?_, ?_, ?_, ?_⟩
  · intro μ x
    unfold restrictF
    split_ifs with hx
    · exact (hA (μ, x) (mem_bondsIn.2 hx)).1
    · exact G.zero_mem_lie
  · apply (le_div_iff₀' hr).mp
    refine norm_restrictF_le_of (div_nonneg hρ hr.le) fun μ x hx hx' ↦ ?_
    exact (le_div_iff₀' hr).mpr (hA (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)).2
  · intro b hb
    exact ite_eq_left (mem_bondsIn.1 hb)
  · intro b hb
    exact ite_eq_right (mt mem_bondsIn.2 hb)

/-- The gradient in Supplement `lem:change-of-base` reads the configuration and the move
only on the bonds of the plaquette. This also covers the diagonal components `μ = ν`. -/
theorem gradU_congr_of_plaqIn {U V : Config N n} {A B : Form1 N n}
    (hU : EqOnBondsIn X U V) (hA : EqOnBondsIn X A B) (a : ℂ)
    {μ ν : Fin 4} {x : Site n} (hx : PlaqIn X μ ν x) :
    gradU a U A (μ, ν) x = gradU a V B (μ, ν) x := by
  change Dfw a U μ (A ν) x = Dfw a V μ (B ν) x
  rw [Dfw_congr a hU μ (A ν) hx.1 hx.2.1]
  simp only [Dfw, hA (ν, x) (mem_bondsIn.2 ⟨hx.1, hx.2.2.1⟩),
    hA (ν, x + unit n μ) (mem_bondsIn.2 ⟨hx.2.1, hx.2.2.2⟩)]

/-- The two descriptions of the gauge domain in Supplement `lem:regular-real-points`
agree at every radius. Minimal coordinate representatives give offsets even when the
offset chart is not injective. This lets a gauge on `boxR` supply a `siteBox` hypothesis. -/
theorem boxR_eq_siteBox (x : Site n) (d : ℕ) :
    boxR x (fun _ ↦ -(d : ℤ)) (fun _ ↦ (d : ℤ)) = (siteBox x d : Set (Site n)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ofs_mem_siteBox x fun i ↦ abs_le.mpr (hz i)
  · intro y hy
    refine ⟨_, ?_, GridMaps.ofs_vma x y⟩
    intro i
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr (Blocks.dinf_le_iff.mp (mem_siteBox.mp hy) i)

/-- A symmetric offset box lies in the corresponding torus ball, as used for the gauges
in Supplement `lem:regular-real-points`. No injectivity of the offset chart is needed. -/
theorem boxR_subset_siteBox (x : Site n) (d : ℕ) :
    boxR x (fun _ ↦ -(d : ℤ)) (fun _ ↦ (d : ℤ)) ⊆ siteBox x d :=
  (boxR_eq_siteBox x d).subset

end Bonds

namespace ChangeOfBase

section Gauge

variable {U V : Config N n} {a r c : ℝ}

/-- Restrict the witnesses for the local gauge of Supplement `lem:change-of-base`
to a smaller set of sites. -/
theorem LocalGauge.restrict {R T : Set (Site n)}
    (hg : LocalGauge G U R a r c) (hT : T ⊆ R) : LocalGauge G U T a r c := by
  obtain ⟨u, B, hu, hB⟩ := hg
  exact ⟨u, B, hu, fun μ x hx hx' ↦ hB μ x (hT hx) (hT hx')⟩

/-- The local gauge of Supplement `lem:change-of-base` is unchanged by extending the
configuration outside the bonds of its domain. -/
theorem LocalGauge.congr [NeZero n] {X : Finset (Site n)}
    (hg : LocalGauge G U X a r c) (hU : EqOnBondsIn X U V) : LocalGauge G V X a r c := by
  obtain ⟨u, B, hu, hB⟩ := hg
  refine ⟨u, B, hu, fun μ x hx hx' ↦ ?_⟩
  obtain ⟨hmem, hle, he⟩ := hB μ x hx hx'
  refine ⟨hmem, hle, ?_⟩
  rw [← he, Config.gauge, Config.gauge, hU (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)]

end Gauge

variable {h m k : ℕ} [NeZero h] [NeZero m]

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "fine" => grid h m (k + 1)
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)

/-- Supply the data of Supplement `lem:change-of-base` from estimates local to `X`.
In the application in `lem:regular-real-points`, the bounds are `ρ = α₁ / 2` and
`γ = α₀ / 2`, with `ρ ≤ c` by `eq:regular-conditions`. The configuration and move
agree with the given ones on all bonds of `X`, and are trivial elsewhere. The forms
and the second entry on the original domain are the given ones. -/
theorem exists_data_of_local {j : ℕ} {β c ρ γ : ℝ} {S : Finset (Site Coarse)}
    {X : Finset (Site Fine)} {U : Config N Fine} {A : Form1 N Fine}
    {F : SecondEntryForms N Fine} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (hγ : 0 ≤ γ)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hnear : ∀ y ∈ S, siteBox (liftSite y) (6 * L) ⊆ X ∧
      LocalGauge G U (siteBox (liftSite y) (6 * L)) ((fine).spacing 0)
        ((fine).spacing (j + 1)) c)
    (hA : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lie ∧ (fine).spacing (j + 1) * ‖A b.1 b.2‖ ≤ ρ)
    (hgrad : ∀ μ ν x, PlaqIn X μ ν x →
      (fine).spacing (j + 1) ^ 2 * ‖gradU ((fine).spacing 0) U A (μ, ν) x‖ ≤ ρ)
    (hF : F.IsFormOf G ((fine).spacing 0) U X J)
    (hsize : F.IsOfSizeOn (S := fine) U X X (j + 1) β γ) :
    ∃ D : Data (h := h) (m := m) (k := k) G β c,
      D.j = j ∧ D.S = S ∧ D.X = X ∧ D.ρ = ρ ∧ D.γ = γ ∧ D.F = F ∧ HEq D.J J ∧
      EqOnBondsIn X D.U U ∧ EqOnBondsIn X D.A A ∧
      ∀ b : Fin 4 × Site Fine, b ∉ bondsIn X → D.U b.1 b.2 = 1 ∧ D.A b.1 b.2 = 0 := by
  obtain ⟨V, hV, hVU, hVoff⟩ := exists_isGField_eqOnBondsIn hU
  obtain ⟨B, hB, hmove, hBA, hBoff⟩ :=
    exists_real_form_eqOnBondsIn ((fine).spacing_pos (j + 1)) hρ hA
  let D : Data (h := h) (m := m) (k := k) G β c :=
    { j := j
      hj := hj
      S := S
      X := X
      U := V
      A := B
      F := F
      J := J
      ρ := ρ
      γ := γ
      ρ_le := hρc
      γ_nonneg := hγ
      gauge := hV
      near := by
        intro y hy
        obtain ⟨hX, hg⟩ := hnear y hy
        have hbox : boxR (liftSite y) (fun _ ↦ -(6 * (L : ℤ))) (fun _ ↦ 6 * (L : ℤ)) ⊆
            siteBox (liftSite y) (6 * L) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using boxR_subset_siteBox (liftSite y) (6 * L)
        exact ⟨fun _ hz ↦ hX (hbox hz), (hg.congr (hVU.symm.mono hX)).restrict hbox⟩
      real := hB
      move := hmove
      grad := by
        intro μ ν x hx
        rw [gradU_congr_of_plaqIn hVU hBA _ hx]
        exact hgrad μ ν x hx
      forms := hF.congr hVU.symm
      size := hsize.congr hVU.symm (Nat.succ_le_succ hjk) }
  exact ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, hVU, hBA,
    fun b hb ↦ ⟨hVoff b hb, hBoff b hb⟩⟩

end ChangeOfBase

end CoreLean.WilsonLoop
