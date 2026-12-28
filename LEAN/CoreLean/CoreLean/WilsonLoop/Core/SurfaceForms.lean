module

public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.TwoMoves

/-!
# The current of a configuration which is trivial next to a surface

Let `W` be a set of sites and `𝖢 = e^{ia₀𝔞}V` a configuration near `W`, where `V` is a gauge field
which is `1` on the bonds with an end outside `W`, and `𝔞` is a `1`-form which vanishes within
`3a₀` of `W`.  Then `J(𝖢) = D^*_V K + p` with `K = D_V 𝔞`, and `p` is the current of `V` next to `W`
and the remainder of the expansion of the current elsewhere.  If the current of `V` is at most
`αa_j⁻³` and `N(𝔞; x) + [𝔞]_β(x) ≤ r` in the unit `a_h`, the five numbers of the forms are at most
`1029Nr + α` (Core, the proof of `lem:cut-source-size`, the first part of the source).

The transports of `V` along paths through `W` are not `1`.  The Hölder quotients of `K` for such
pairs of sites are bounded because `K` vanishes next to `W` (`HolderBoundOn.of_eq_zero_near`).

## Main definitions

* `IsSurfaceMove`: the suppositions on `V` and `𝔞`.
* `SecondEntryForms.ofSurfaceMove`: the forms of the current of `e^{ia₀𝔞}V`.

## Main statements

* `HolderBoundOn.of_eq_zero_near`: the Hölder bound over `V` from that over `1`.
* `SecondEntryForms.isFormOf_ofSurfaceMove`, `IsSurfaceMove.isOfSizeOn`.

## References

* Core `lem:cut-source-size`, `eq:current-expansion`, `eq:current-remainder`, `eq:holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ}

/-! ### The Hölder bound over a configuration which is trivial outside a set -/

/-- **A path into a set** has a bond which enters it. -/
theorem exists_mem_isPath_enters {n : ℕ} {Z : Finset (Site n)} {γ : List (Bond n)} {x : Site n}
    (hγ : IsPath x γ) (hx : x ∉ Z) (h : pend x γ ∈ Z) : ∃ b ∈ γ, b.site ∉ Z ∧ b.plus ∈ Z := by
  induction γ generalizing x with
  | nil => exact absurd h hx
  | cons b γ ih =>
    obtain ⟨hb, hγ'⟩ := hγ
    by_cases hp : b.plus ∈ Z
    · exact ⟨b, List.mem_cons_self, hb ▸ hx, hp⟩
    · obtain ⟨b', hb', h'⟩ := ih hγ' hp h
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- **The Hölder bound over a gauge field which is `1` outside `W`** (Core, the proof of
`lem:cut-source-size`), for functions which vanish within `2a₀` of `W`: it follows with the factor
`2` from the bound of the differences `‖f(z') - f(z)‖` at the sites which are not within `a₀` of
`W`, at every smaller scale.  A path which meets `W` has transports other than `1`, but then `f` is
at both ends bounded by its differences to sites near `W`, where it vanishes. -/
theorem HolderBoundOn.of_eq_zero_near {n : ℕ} [NeZero n] {G : GaugeGroup N} {V : Config N n}
    {X W T : Finset (Site n)} {s s' : ℕ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N n} {c β : ℝ} {x : Site n} (hV : IsGField G V) (hs : 0 < s) (hss : s ≤ s')
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (hT : siteNbhd {x} (2 * s') ⊆ T)
    (hV₁ : ∀ b ∉ bondsIn W, b.2 ∈ T → V b.1 b.2 = 1)
    (h₀ : ∀ i, ∀ z ∈ siteNbhd W 2, f i z = 0)
    (hf : ∀ i, ∀ z ∈ T \ siteNbhd W 1, siteNbhd {z} s' ⊆ T → ∀ z' ∈ T \ siteNbhd W 1, d1 z z' ≤ s' →
      ‖f i z' - f i z‖ ≤ c * ((d1 z z' : ℝ) / s') ^ β) :
    HolderBoundOn V X {x} s cell f (2 * c) β := by
  intro i y x' γ hy _ hγ h0 hd _
  obtain rfl := mem_singleton.1 hy
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hT' {z : Site n} (hz : d1 y z ≤ 2 * s') : z ∈ T :=
    hT (mem_siteNbhd.2 ⟨y, mem_singleton_self y,
      (dinf_le_d1 _ _).trans ((d1_comm _ _).trans_le hz)⟩)
  have hTz {z : Site n} (hz : d1 y z ≤ s') : siteNbhd {z} s' ⊆ T := fun w hw ↦ hT (by
    obtain ⟨z', hz', hwz⟩ := mem_siteNbhd.1 hw
    obtain rfl := mem_singleton.1 hz'
    have h₁ := dinf_triangle w z' y
    have h₂ := (dinf_comm z' y).trans_le ((dinf_le_d1 _ _).trans hz)
    exact mem_siteNbhd.2 ⟨y, mem_singleton_self y, by omega⟩)
  have hr : c * ((d1 y x' : ℝ) / s') ^ β ≤ c * ((d1 y x' : ℝ) / s) ^ β := by
    have : (s : ℝ) ≤ s' := by exact_mod_cast hss
    gcongr
  -- the value at a site which is near `W` in the unit of the distance of the pair
  have key {e w : Site n} (he : d1 y e ≤ s') (hw : w ∈ siteNbhd W 1) (hew : d1 e w ≤ d1 y x') :
      ‖f i e‖ ≤ c * ((d1 y x' : ℝ) / s') ^ β := by
    by_cases heZ : e ∈ siteNbhd W 1
    · rw [h₀ i e (siteNbhd_mono subset_rfl one_le_two heZ), norm_zero]
      positivity
    obtain ⟨q, hq⟩ := exists_shortest e w
    obtain ⟨b, hb, hb₁, hb₂⟩ := exists_mem_isPath_enters hq.1 heZ (hq.2.1.symm ▸ hw)
    have hbd := (between_of_shortest hq b hb).1
    have hb₀ : f i b.site = 0 := h₀ i _ (by
      obtain ⟨v, hv, hbv⟩ := mem_siteNbhd.1 hb₂
      exact mem_siteNbhd.2 ⟨v, hv, (dinf_triangle _ b.plus _).trans
        (add_le_add ((dinf_le_d1 _ _).trans (d1_plus b)) hbv)⟩)
    have hle : d1 e b.site ≤ d1 y x' := by omega
    have h₁ := hf i e (mem_sdiff.2 ⟨hT' (by omega), heZ⟩) (hTz he) b.site (mem_sdiff.2
      ⟨hT' ((d1_triangle y e _).trans (by omega)), hb₁⟩) (by omega)
    rw [hb₀, zero_sub, norm_neg] at h₁
    refine h₁.trans ?_
    have : (d1 e b.site : ℝ) ≤ d1 y x' := by exact_mod_cast hle
    gcongr
  by_cases H : ∃ w ∈ siteNbhd W 1, d1 y w ≤ d1 y x' ∧ d1 x' w ≤ d1 y x'
  · obtain ⟨w, hw, h₁, h₂⟩ := H
    calc _ ≤ ‖Ad (V.hol γ) (f i x')‖ + ‖f i y‖ := norm_sub_le _ _
      _ = ‖f i x'‖ + ‖f i y‖ := by rw [GaugeGroup.opNorm_Ad (hV.hol_mem γ)]
      _ ≤ c * ((d1 y x' : ℝ) / s) ^ β + c * ((d1 y x' : ℝ) / s) ^ β :=
        add_le_add ((key (by omega) hw h₂).trans hr) ((key (by simp [d1_self]) hw h₁).trans hr)
      _ = _ := by ring
  push Not at H
  have hol : V.hol γ = 1 := AxialReference.hol_one γ fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    have hW {z : Site n} (hz : d1 y z + d1 z x' = d1 y x') : z ∉ W := fun hzW ↦
      (H z (subset_siteNbhd _ _ hzW) (by omega)).not_ge (by rw [d1_comm]; omega)
    obtain ⟨z, ν, _ | _⟩ := b
    · have := hV₁ (ν, z - unit n ν) (fun h ↦ hW h₂ (mem_bondsIn.1 h).1) (hT' (z := z - unit n ν) (by
        have : d1 y (z - unit n ν) + d1 (z - unit n ν) x' = d1 y x' := h₂
        omega))
      simpa [Config.val] using this
    · exact hV₁ (ν, z) (fun h ↦ hW h₁ (mem_bondsIn.1 h).1) (hT' (z := z) (by
        have : d1 y z + d1 z x' = d1 y x' := h₁
        omega))
  have hy' : y ∉ siteNbhd W 1 := fun h ↦
    (H y h (by simp [d1_self])).not_ge (d1_comm _ _).le
  have hx' : x' ∉ siteNbhd W 1 := fun h ↦ (H x' h le_rfl).not_ge (by simp [d1_self])
  rw [hol, Ad_one]
  refine (hf i y (mem_sdiff.2 ⟨hT' (by simp [d1_self]), hy'⟩) (hTz (by simp [d1_self])) x'
    (mem_sdiff.2 ⟨hT' (by omega), hx'⟩) (by omega)).trans (hr.trans ?_)
  have : 0 ≤ c * ((d1 y x' : ℝ) / s) ^ β := by positivity
  linarith

/-! ### The forms -/

variable [NeZero N] {S : Scales} {G : GaugeGroup N} {hG : G.LieInput}

/-- **A configuration `e^{ia₀𝔞}V` next to a surface** (Core `lem:cut-source-size`(a), (b), and the
first step of its proof), at the sites of a set `T`: the gauge field `V` is `1` on the bonds with an
end outside `W`, the form `𝔞` vanishes within `3a₀` of `W`, and at the other sites
`N(𝔞; x) + [𝔞]_β(x)` is at most `r` in the unit `a_h`, with the differences and transports of `1`.
-/
structure IsSurfaceMove (G : GaugeGroup N) (W T : Finset (Site S.size)) (h : ℕ) (β r : ℝ)
    (V : Config N S.size) (A : Form1 N S.size) : Prop where
  /-- `V` is a gauge field. -/
  isGField : IsGField G V
  /-- `V = 1` on the bonds with an end outside `W`. -/
  eq_one : ∀ b ∉ bondsIn W, b.2 ∈ T → V b.1 b.2 = 1
  /-- `𝔞` has its values in `𝔤ᶜ`. -/
  form_mem : ∀ b ∈ bondsIn T, A b.1 b.2 ∈ G.lieC
  /-- `𝔞` vanishes within `3a₀` of `W`. -/
  form_eq_zero : ∀ x ∈ siteNbhd W 3, ∀ μ, A μ x = 0
  /-- `N(𝔞; x) ≤ r` in the unit `a_h`. -/
  unitNorm_le : ∀ x ∈ T \ siteNbhd W 1, unitNorm 1 A (S.spacing h) x ≤ r
  /-- The increments of the first differences of `𝔞`, in the unit `a_h`, from the sites whose
  neighbourhood of this size lies in `T`. -/
  gradIncrement_le : ∀ x ∈ T \ siteNbhd W 1, siteNbhd {x} (S.L ^ h) ⊆ T →
    ∀ z ∈ T \ siteNbhd W 1, d1 x z ≤ S.L ^ h →
    S.spacing h ^ 2 * gradIncrement 1 A x z [] ≤ r * ((d1 x z : ℝ) / S.L ^ h) ^ β

/-- **The forms of the current of `e^{ia₀𝔞}V`** (Core, the proof of `lem:cut-source-size`):
`K = D_V 𝔞`, `ψ = 0`, and `p = J(e^{ia₀𝔞}V) - D^*_V K`. -/
def SecondEntryForms.ofSurfaceMove (hG : G.LieInput) (V : Config N S.size) (A : Form1 N S.size) :
    SecondEntryForms N S.size :=
  .ofMove (S.spacing 0 : ℂ) hG V V A + .ofP (current (S.spacing 0 : ℂ) hG V)

namespace IsSurfaceMove

variable {W T X : Finset (Site S.size)} {h : ℕ} {β r : ℝ} {V : Config N S.size}
  {A : Form1 N S.size}

omit [NeZero N] in
/-- At the surface, the remainder `p` is the current of the moved configuration after subtracting
the divergence of `K = D_V 𝔞` (Core, proof of `lem:cut-source-size`). -/
theorem ofSurfaceMove_p (μ : Fin 4) (x : Site S.size) :
    (SecondEntryForms.ofSurfaceMove hG V A).p μ x =
      current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A V) μ x -
        Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V A) μ x := by
  simp only [SecondEntryForms.ofSurfaceMove, SecondEntryForms.add_p, SecondEntryForms.ofMove_p,
    SecondEntryForms.ofP_p, Pi.add_apply, Pi.sub_apply]
  abel

/-- They are forms of the current of `e^{ia₀𝔞}V`. -/
theorem isFormOf_ofSurfaceMove (hGc : G.carrier ≤ G.complexified)
    (H : IsSurfaceMove G W T h β r V A) (hX : X ⊆ T) :
    (SecondEntryForms.ofSurfaceMove hG V A).IsFormOf G (S.spacing 0 : ℂ) V X
      fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A V) b.1.1 b.1.2 := by
  have hV (μ : Fin 4) (x : Site S.size) := hGc (H.isGField μ x)
  have h := (SecondEntryForms.isFormOf_ofMove (S.spacing 0 : ℂ) hG (X := X) (fun b _ ↦ hV _ _)
    (fun b _ ↦ hV _ _) fun b hb ↦ H.form_mem b (bondsIn_mono hX hb)).add hG
      (SecondEntryForms.isFormOf_ofP (J := fun b ↦ current (S.spacing 0 : ℂ) hG V b.1.1 b.1.2)
        (fun b _ ↦ current_mem _ hG hV _ _) fun _ _ ↦ rfl)
  exact cast (congrArg _ (funext fun _ ↦ sub_add_cancel _ _)) h

omit [NeZero N] in
/-- `K` vanishes within `2a₀` of `W`. -/
theorem K_eq_zero (H : IsSurfaceMove G W T h β r V A) {x : Site S.size} (hx : x ∈ siteNbhd W 2)
    (μ ν : Fin 4) : D1 (S.spacing 0 : ℂ) V A μ ν x = 0 := by
  have h₁ (κ : Fin 4) : x + unit _ κ ∈ siteNbhd W 3 := by
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
    refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ x _).trans ?_⟩
    have := dinf_add_unit x κ
    omega
  have h₂ := H.form_eq_zero x (siteNbhd_mono subset_rfl (by norm_num) hx)
  simp [D1, Dfw, h₂, H.form_eq_zero _ (h₁ _), Ad]

omit [NeZero N] in
/-- `K` at the other sites is that over `1`. -/
theorem K_eq (H : IsSurfaceMove G W T h β r V A) {x : Site S.size} (hxT : x ∈ T)
    (hx : x ∉ siteNbhd W 1) (μ ν : Fin 4) :
    D1 (S.spacing 0 : ℂ) V A μ ν x = D1 (S.spacing 0 : ℂ) 1 A μ ν x := by
  have h₁ (κ : Fin 4) : V κ x = 1 := H.eq_one (κ, x) (fun h ↦
    hx (subset_siteNbhd _ _ (mem_bondsIn.1 h).1)) hxT
  simp only [D1, Dfw, h₁, Pi.one_apply]

/-- **The five numbers of the forms of the current next to a surface** (Core, the proof of
`lem:cut-source-size`: "the first part is … with forms of the size `C(α₀ + r)`"), at a site `x`
whose unit `a_j` is at most `a_h`: they are at most `1029Nr + α`, if the current of `V` is at most
`αa_j⁻³` at the bonds of `x` whenever `x` is within `2a₀` of `W`, and `r ≤ (48√N)⁻¹`. -/
theorem isOfSizeOn (hGc : G.carrier ≤ G.complexified) (H : IsSurfaceMove G W T h β r V A)
    {x : Site S.size} {j : ℕ} {α : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hr' : r ≤ 1 / (48 * √N))
    (hα : 0 ≤ α) (hj : j ≤ h)
    (hT : siteNbhd {x} (2 * S.L ^ h) ⊆ T)
    (hJ : x ∈ siteNbhd W 2 → ∀ μ,
      S.spacing j ^ 3 * ‖current (S.spacing 0 : ℂ) hG V μ x‖ ≤ α) :
    (SecondEntryForms.ofSurfaceMove hG V A).IsOfSizeOn V X {x} j β (1029 * N * r + α) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hh := S.spacing_pos h
  have hjp := S.spacing_pos j
  have hjh : S.spacing j ≤ S.spacing h := S.spacing_monotone hj
  have hLh : 1 ≤ S.L ^ h := Nat.one_le_pow _ _ S.L_pos
  have hNr : 0 ≤ N * r := by positivity
  have hrN : r ≤ N * r := le_mul_of_one_le_left hr hN
  have hC : 0 ≤ 1029 * N * r + α := by positivity
  have hxT : x ∈ T := hT (subset_siteNbhd _ _ (mem_singleton_self x))
  have hKf : (SecondEntryForms.ofSurfaceMove hG V A).K = D1 (S.spacing 0 : ℂ) V A :=
    add_zero _
  have hψf : (SecondEntryForms.ofSurfaceMove hG V A).ψ = 0 := add_zero _
  -- `K` at one site
  have hK₁ {z : Site S.size} (hz : z ∈ T \ siteNbhd W 1) (μ ν : Fin 4) :
      S.spacing h ^ 2 * ‖D1 (S.spacing 0 : ℂ) V A μ ν z‖ ≤ 2 * r := by
    obtain ⟨hzT, hzW⟩ := mem_sdiff.1 hz
    have hg (i : Fin 4 × Fin 4) := (sq_mul_norm_gradU_le_unitNorm (U := 1) (c := A) hh.le i).trans
      (H.unitNorm_le z hz)
    rw [H.K_eq hzT hzW]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    have h₁ := hg (μ, ν)
    have h₂ := hg (ν, μ)
    simp only [gradU] at h₁ h₂
    linarith
  have hK₀ (μ ν : Fin 4) : S.spacing h ^ 2 * ‖D1 (S.spacing 0 : ℂ) V A μ ν x‖ ≤ 2 * r := by
    by_cases hx : x ∈ siteNbhd W 2
    · rw [H.K_eq_zero hx, norm_zero, mul_zero]
      positivity
    · exact hK₁ (mem_sdiff.2 ⟨hxT, fun h' ↦ hx (siteNbhd_mono subset_rfl one_le_two h')⟩) μ ν
  -- the increments of `K` over `1`
  have hinc (i : Fin 4 × Fin 4) (z) (hz : z ∈ T \ siteNbhd W 1)
      (hzT : siteNbhd {z} (S.L ^ h) ⊆ T) (z') (hz' : z' ∈ T \ siteNbhd W 1)
      (hd : d1 z z' ≤ S.L ^ h) :
      ‖D1 (S.spacing 0 : ℂ) V A i.1 i.2 z' - D1 (S.spacing 0 : ℂ) V A i.1 i.2 z‖ ≤
        2 * r / S.spacing h ^ 2 * ((d1 z z' : ℝ) / (S.L ^ h : ℕ)) ^ β := by
    have h₀ := H.gradIncrement_le z hz hzT z' hz' hd
    have h₁ (i : Fin 4 × Fin 4) : ‖gradU (S.spacing 0 : ℂ) 1 A i z' -
        gradU (S.spacing 0 : ℂ) 1 A i z‖ ≤ gradIncrement 1 A z z' [] := by
      have h : ‖Ad ((1 : Config N S.size).hol []) (gradU (S.spacing 0 : ℂ) 1 A i z') -
          gradU (S.spacing 0 : ℂ) 1 A i z‖ ≤ gradIncrement 1 A z z' [] :=
        norm_le_pi_norm (fun i ↦ Ad ((1 : Config N S.size).hol [])
          (gradU (S.spacing 0 : ℂ) 1 A i z') - gradU (S.spacing 0 : ℂ) 1 A i z) i
      rwa [Config.hol_one, Ad_one] at h
    have h₂ := h₁ (i.1, i.2)
    have h₃ := h₁ (i.2, i.1)
    simp only [gradU] at h₂ h₃
    rw [H.K_eq (mem_sdiff.1 hz).1 (mem_sdiff.1 hz).2,
      H.K_eq (mem_sdiff.1 hz').1 (mem_sdiff.1 hz').2]
    have h₄ : ‖D1 (S.spacing 0 : ℂ) 1 A i.1 i.2 z' - D1 (S.spacing 0 : ℂ) 1 A i.1 i.2 z‖ ≤
        2 * gradIncrement 1 A z z' [] := by
      simp only [D1, sub_sub_sub_comm (Dfw _ _ _ _ z')]
      exact (norm_sub_le _ _).trans (by linarith)
    refine h₄.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    push_cast
    linarith
  have hs₂ : S.spacing j ^ 2 ≤ S.spacing h ^ 2 := by gcongr
  refine ⟨fun y hy μ ν _ ↦ ?_, ?_, fun _ _ _ ↦ by simpa [hψf] using hC, ?_, fun b _ hbx ↦ ?_⟩
  · obtain rfl := mem_singleton.1 hy
    rw [hKf]
    exact (mul_le_mul_of_nonneg_right hs₂ (norm_nonneg _)).trans ((hK₀ μ ν).trans (by linarith))
  · rw [hKf]
    refine (HolderBoundOn.of_eq_zero_near (W := W) H.isGField (Nat.one_le_pow _ _ S.L_pos)
      (Nat.pow_le_pow_right S.L_pos hj) hβ (by positivity) hT H.eq_one
        (fun i z hz ↦ H.K_eq_zero hz i.1 i.2) hinc).mono_const ?_
    rw [← mul_div_assoc]
    exact div_le_div₀ hC (by linarith) (by positivity) hs₂
  · rw [hψf]
    exact HolderBoundOn.zero (by positivity)
  obtain ⟨μ, y⟩ := b
  obtain rfl : y = x := mem_singleton.1 hbx
  have hb : (μ, y) ∈ innerBondsIn (siteNbhd {y} 1) :=
    mk_mem_innerBondsIn_siteNbhd (mem_singleton_self y) μ
  rw [ofSurfaceMove_p]
  by_cases hy : y ∈ siteNbhd W 2
  · -- next to `W` the forms `𝔞` and `K` vanish
    have hz {z : Site S.size} (hz : z ∈ siteNbhd {y} 1) : z ∈ siteNbhd W 3 := by
      obtain ⟨y', hy', hzy⟩ := mem_siteNbhd.1 hz
      obtain rfl := mem_singleton.1 hy'
      obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
      exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ _ _).trans (add_le_add hzy hyw)⟩
    have h₁ : current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A V) μ y =
        current (S.spacing 0 : ℂ) hG V μ y :=
      current_congr_of_eqOnBondsIn _ hG (D := siteNbhd {y} 1) (fun b hb ↦ by
        simp [expMul, H.form_eq_zero _ (hz (mem_bondsIn.1 hb).1)]) hb
    have h₂ : Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V A) μ y = 0 := by
      refine (SecondEntryForms.Ds2_congr_K _ V (K := 0) (fun z κ ν hp ↦ ?_) hb).trans (by
        simp [Ds2, Dbw, Ad])
      obtain ⟨h₀, h₁, h₂, h₃⟩ := plaqCorners_subset_iff.1 hp
      simp [D1, Dfw, H.form_eq_zero _ (hz h₀), H.form_eq_zero _ (hz h₁),
        H.form_eq_zero _ (hz h₂), Ad]
    rw [h₁, h₂, sub_zero]
    exact (hJ hy μ).trans (by linarith)
  · -- elsewhere `V = 1` at the plaquettes of the bond
    have hz {z : Site S.size} (hz : z ∈ siteNbhd {y} 1) : z ∈ T \ siteNbhd W 1 := by
      refine mem_sdiff.2 ⟨hT (siteNbhd_mono subset_rfl
        (hLh.trans (Nat.le_mul_of_pos_left _ two_pos)) hz), fun h' ↦ hy ?_⟩
      obtain ⟨y', hy', hzy⟩ := mem_siteNbhd.1 hz
      obtain rfl := mem_singleton.1 hy'
      obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 h'
      refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ z _).trans ?_⟩
      rw [dinf_comm] at hzy
      omega
    have hV : EqOnBondsIn (siteNbhd {y} 1) V 1 := fun b hb ↦ by
      obtain ⟨hT', hW⟩ := mem_sdiff.1 (hz (mem_bondsIn.1 hb).1)
      exact H.eq_one b (fun h ↦ hW (subset_siteNbhd _ _ (mem_bondsIn.1 h).1)) hT'
    have h₁ : current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A V) μ y =
        current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A 1) μ y :=
      current_congr_of_eqOnBondsIn _ hG (D := siteNbhd {y} 1) (fun b hb ↦ by
        simp only [expMul, hV b hb]) hb
    have h₂ : Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V A) μ y =
        Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 A) μ y :=
      (Ds2_congr _ hV _ hb).trans (SecondEntryForms.Ds2_congr_K _ _ (fun z κ ν hp ↦
        D1_congr_of_eqOnBondsIn _ hV (fun _ _ ↦ rfl) hp) hb)
    have hstencil {ν : Fin 4} {z : Site S.size} (hz' : z ∈ ({y, y - unit _ ν} : Finset _)) :
        z ∈ siteNbhd {y} 1 := by
      rcases mem_insert.1 hz' with rfl | h'
      · exact subset_siteNbhd _ _ (mem_singleton_self z)
      · rw [mem_singleton.1 h']
        exact mem_siteNbhd.2 ⟨y, mem_singleton_self y, dinf_sub_unit _ _⟩
    have h₃ := pow_mul_norm_current_sub_sub_le_of_unit (S := S) (A := 0) (c := A) (c' := 0) (U := 1)
      (a := S.spacing h) (τ := 0) (m := r) (t := 0) hG hGc
      (fun _ _ ↦ G.carrier.one_mem) (S.spacing_monotone h.zero_le) (D := siteNbhd {y} 1)
      (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem)
      (fun b hb ↦ H.form_mem b (bondsIn_mono (fun z hz' ↦ (mem_sdiff.1 (hz hz')).1) hb))
      (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) hb (fun _ _ _ _ ↦ unitNorm_zero.le)
      (fun ν _ z hz' ↦ H.unitNorm_le z (hz (hstencil hz')))
      (fun _ _ _ _ ↦ unitNorm_zero.trans_le hr) (fun _ _ _ _ ↦ by simp [plaq, hs, hs2, ntr])
      (by norm_num) (by norm_num) (by simp) hr'
    have e (U : Config N S.size) : expMul (S.spacing 0 : ℂ) (0 : Form1 N S.size) U = U := by
      ext1 μ; ext1 x
      simp [expMul]
    have e₁ : current (S.spacing 0 : ℂ) hG (1 : Config N S.size) μ y = 0 := by
      rw [current_one]
      rfl
    simp only [e, e₁, sub_zero] at h₃
    rw [h₁, h₂]
    have h₄ : S.spacing j ^ 3 ≤ S.spacing h ^ 3 := by gcongr
    exact (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)).trans (h₃.trans (by linarith))

end IsSurfaceMove

end CoreLean.WilsonLoop
