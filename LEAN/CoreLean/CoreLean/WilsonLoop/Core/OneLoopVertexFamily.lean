module

public import CoreLean.WilsonLoop.Core.BlochVertexFamily
public import CoreLean.WilsonLoop.Core.VertexFamilyConst
public import CoreLean.WilsonLoop.Core.VertexFamilyAdjoint
public import CoreLean.WilsonLoop.Core.VertexFamilySMul
public import CoreLean.WilsonLoop.Core.VertexSymbolsOneLoopBounds

/-!
# Vertex families with one-loop bounds

A vertex family of operators of the `ℓ²` fields of the tori (`IsVertexFamilyAlong`) whose symbols
have the bounds of a one-loop integrand (`VertexSymbols.HasOneLoopDegree`), with an explicit
constant.  The rules for sums, composites, transposes, constants and inverses of both notions fit
together, so the vertices of an operator which is built from others by these operations are bounded
by following its construction, without the symbols.  This is the count of the degrees in Supplement
`S-prop:current-terms`(d).

## Main definitions

* `IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M`: `A` is a vertex family with symbols of the
  degree `w` at `0`, the cost `κ` of an insertion, and the constant `M`.

## Main statements

* `IsOneLoopVertexFamily.add`, `.neg`, `.sub`, `.const_smul`, `.const`, `.comp`, `.adjoint`,
  `.ringInverse`; `.of_apply_zero` for the families which vanish at `0` on the large tori.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`, `S-lem:one-loop-lipschitz`,
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

/-- **The bounds of a complex multiple of the symbols.** -/
theorem VertexSymbols.HasOneLoopDegree.const_smul {E F F' V V' D D' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Fintype D] [Fintype D'] {e : RealForm F V}
    {e' : RealForm F' V'} {s : VertexSymbols E D V D' V'} {w κ M : ℝ}
    (hs : s.HasOneLoopDegree e e' w κ M) (r : ℂ) :
    (r • s).HasOneLoopDegree e e' w κ (‖r‖ * M) where
  zero_order := by simpa using hs.zero_order.const_smul r
  first_order ν X hX := by simpa using (hs.first_order ν X hX).const_smul r
  first_order' μ X hX := by simpa using (hs.first_order' μ X hX).const_smul r
  second_order μ ν X hX := by
    obtain ⟨a, b, ha, hb, hab⟩ := hs.second_order μ ν X hX
    refine ⟨_, _, ha.const_smul r, hb.const_smul r, fun q p ↦ ?_⟩
    simp [hab]

variable {D D' D'' E E₀ E₀' E₀'' V₀ V₀' V₀'' : Type*} [Fintype D] [Fintype D'] [Fintype D'']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀']
  [NormedAddCommGroup E₀''] [InnerProductSpace ℝ E₀''] [FiniteDimensional ℝ E₀'']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀'] [AddCommGroup V₀'']
  [Module ℂ V₀''] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y'' a)]

/-- **A vertex family with one-loop bounds** (Supplement `S-prop:current-terms`(d),
`S-eq:vertex-symbols`): a vertex family `A` of maps of the `ℓ²` fields of the tori whose symbols
have the degree `w` at `0` and the cost `κ` of an insertion, with the constant `M`. -/
def IsOneLoopVertexFamily (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' V₀')
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀') (w κ M : ℝ) : Prop :=
  ∃ s : VertexSymbols E D V₀ D' V₀',
    IsVertexFamilyAlong l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ρ σ A s ∧
    s.HasOneLoopDegree e₀ e₀' w κ M

namespace IsOneLoopVertexFamily

variable {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'} {e₀'' : RealForm E₀'' V₀''}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {τ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y'' a ↦ E₀'')}
  {A B : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {w w' κ κ' M M' : ℝ}

/-- The bounds hold with any larger constant. -/
theorem mono (h : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) (hM : M ≤ M') :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M' :=
  h.imp fun _ hs ↦ ⟨hs.1, hs.2.mono hM⟩

/-- The bounds hold with any larger cost of an insertion. -/
theorem mono_degree (h : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) (hκ : κ ≤ κ') :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ' M :=
  h.imp fun _ hs ↦ ⟨hs.1, hs.2.mono_degree hκ⟩

/-- The constant is nonnegative. -/
theorem nonneg (h : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) : 0 ≤ M :=
  h.elim fun _ hs ↦ hs.2.nonneg

/-- **The bounds of a sum** of two families: the constants add. -/
theorem add (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (hB : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ B w κ M') :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ (fun a q b ↦ A a q b + B a q b) w κ (M + M') := by
  obtain ⟨_, hs, hsb⟩ := hA
  obtain ⟨_, ht, htb⟩ := hB
  exact ⟨_, hs.add ht, hsb.add htb⟩

/-- The bounds of the negative of a family. -/
theorem neg (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ (fun a q b ↦ -A a q b) w κ M := by
  obtain ⟨_, hs, hsb⟩ := hA
  exact ⟨_, hs.neg, hsb.neg⟩

/-- The bounds of a difference of two families: the constants add. -/
theorem sub (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (hB : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ B w κ M') :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ (fun a q b ↦ A a q b - B a q b) w κ (M + M') := by
  obtain ⟨_, hs, hsb⟩ := hA
  obtain ⟨_, ht, htb⟩ := hB
  exact ⟨_, hs.sub ht, hsb.sub htb⟩

/-- The bounds of a real multiple of a family. -/
theorem const_smul (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) (r : ℝ) :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ (fun a q b ↦ r • A a q b) w κ (|r| * M) := by
  obtain ⟨_, hs, hsb⟩ := hA
  exact ⟨_, hs.const_smul r, by simpa using hsb.const_smul (r : ℂ)⟩

/-- **The bounds of a finite sum** of families. -/
theorem sum {ι : Type*} (s : Finset ι) {A : ι → ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {M : ι → ℝ} (hs : s.Nonempty)
    (hA : ∀ i ∈ s, IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ (A i) w κ (M i)) :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ (fun a q b ↦ ∑ i ∈ s, A i a q b) w κ
      (∑ i ∈ s, M i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sum_singleton] using hA i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.sum_cons]
    exact (hA i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hA j (Finset.mem_cons_of_mem hj))

/-- **A constant family has the bounds of its symbol**, a singular factor, and no vertices. -/
theorem const
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    {C : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q).toLinearMap)
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D' → V₀')}
    (hc₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (C a q).toLinearMap)) fun p' _ ↦ c₀ p')
    (hM : IsSingularFactor w M fun q ↦ e₀.cellL e₀' (c₀ q)) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ (fun a q _ ↦ C a q) w κ M :=
  ⟨_, .const hρ hσ hC hc₀, VertexSymbols.hasOneLoopDegree_const hM⟩

/-- **A Bloch vertex family which is constant in the fields**, as a family with one-loop bounds in
any other field: those of its symbol. -/
theorem of_isBlochVertexFamilyAlong_const {Dz Z' : Type*} [AddCommGroup Z'] [Module ℂ Z']
    {Yz Z : α → Type*} [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, NormedAddCommGroup (Z a)]
    [∀ a, NormedSpace ℝ (Z a)] {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
    {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {C : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    {s : BlochVertexSymbols Dz Z' D V₀ D' V₀'}
    (hC : IsBlochVertexFamilyAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ez ζ ρ σ (fun a q _ ↦ C a q) s)
    (hM : IsSingularFactor w M fun q ↦ e₀.cellL e₀' (s.f₀ q)) :
    IsOneLoopVertexFamily (E := E) l c c' e₀ e₀' ρ σ (fun a q _ ↦ C a q) w κ M :=
  ⟨VertexSymbols.const s.f₀,
    { isComplexification_left := hC.isComplexification_left
      isComplexification_right := hC.isComplexification_right
      isCovariantNear := hC.isCovariantNear.mono fun _ h q g ↦
        .of_forall fun _ ↦ (h q g).self_of_nhds
      contDiffAt := .of_forall fun _ _ ↦ contDiffAt_const
      symbol_zero := hC.symbol_zero
      hasVertexSymbols := HasVertexSymbolsAlong.const C },
    VertexSymbols.hasOneLoopDegree_const hM⟩

/-- The bounds depend on the family only through its values. -/
theorem congr (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (h : ∀ a q b, A a q b = B a q b) : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ B w κ M :=
  (funext fun a ↦ funext fun q ↦ funext (h a q) : A = B) ▸ hA

/-- A family which vanishes at `0` on the large tori has the symbol `0` there, and then the degree
at `0` and the cost of an insertion may be exchanged. -/
private theorem exists_symbol_zero (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) (h₁ : w + κ ≤ w' + κ') (h₂ : w + 2 * κ ≤ w' + 2 * κ') :
    ∃ s : VertexSymbols E D V₀ D' V₀',
      IsVertexFamilyAlong l c c' (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
        (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) ρ σ A s ∧
      s.HasOneLoopDegree e₀ e₀' w' κ' M ∧ s.f₀ = 0 := by
  obtain ⟨s, hs, hsb⟩ := hA
  refine ⟨s.withSymbolZero 0, hs.withSymbolZero ((IsTorusSymbolAlong.const _ 0).congr'
    (h0.mono fun _ h0 _ _ ↦ by
      rw [h0, ContinuousLinearMap.toLinearMap_zero, map_zero, blochFibre_zero])
    fun _ _ ↦ rfl), ⟨?_, fun ν X hX ↦ ?_, fun μ X hX ↦ ?_, fun μ ν X hX ↦ ?_⟩, rfl⟩
  · have h : (fun q ↦ e₀.cellL e₀' ((s.withSymbolZero 0).f₀ q)) = fun _ ↦ 0 :=
      funext fun _ ↦ map_zero _
    rw [h]
    exact isSingularFactor_zero hsb.nonneg
  · exact (hsb.first_order ν X hX).mono_degree h₁
  · exact (hsb.first_order' μ X hX).mono_degree h₁
  · obtain ⟨a, b, ha, hb, hab⟩ := hsb.second_order μ ν X hX
    exact ⟨a, b, ha.mono_degree h₂, hb.mono_degree h₂, hab⟩

/-- **The degrees of a family which vanishes at `0`** on the large tori: only those of its vertices
matter, `w + κ` for one insertion and `w + 2κ` for two.  The degree at `0` may be negative. -/
theorem mono_of_apply_zero (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) (h₁ : w + κ ≤ w' + κ') (h₂ : w + 2 * κ ≤ w' + 2 * κ') :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w' κ' M :=
  (hA.exists_symbol_zero h0 h₁ h₂).imp fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **A family which vanishes at `0`** on the large tori has the symbol `0` there, so the degree of
its vertices of first order may be counted as the cost of an insertion. -/
theorem of_apply_zero (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) (hw : 0 ≤ w) :
    IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A 0 (w + κ) M :=
  hA.mono_of_apply_zero h0 (by linarith) (by linarith)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀']

/-- **The bounds of a composite**: the degrees at `0` add.  The degree of a factor which vanishes at
`0` on the large tori may be negative. -/
theorem comp_of_nonneg_or_apply_zero {Γ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y' a ↦ E₀') →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    (hΓ : IsOneLoopVertexFamily l c' c'' e₀' e₀'' σ τ Γ w κ M)
    (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w' κ M')
    (hw : 0 ≤ w ∨ ∀ᶠ a in l, ∀ q, Γ a q 0 = 0) (hw' : 0 ≤ w' ∨ ∀ᶠ a in l, ∀ q, A a q 0 = 0)
    {v : ℝ} (hv : w + w' = v) :
    IsOneLoopVertexFamily l c c'' e₀ e₀'' ρ τ (fun a q b ↦ Γ a q b ∘L A a q b) v κ
      (6 * M * M') := by
  have := e₀.finiteDimensional_complex
  have := e₀'.finiteDimensional_complex
  have := e₀''.finiteDimensional_complex
  subst hv
  obtain ⟨_, ht, htb, h⟩ : ∃ t : VertexSymbols E D' V₀' D'' V₀'', IsVertexFamilyAlong l c' c''
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y'' a ↦ e₀'') 2) σ τ Γ t ∧
      t.HasOneLoopDegree e₀' e₀'' w κ M ∧ (0 ≤ w ∨ t.f₀ = 0) := by
    rcases hw with hw | hw
    · exact hΓ.imp fun _ h ↦ ⟨h.1, h.2, .inl hw⟩
    · exact (hΓ.exists_symbol_zero hw le_rfl le_rfl).imp fun _ h ↦ ⟨h.1, h.2.1, .inr h.2.2⟩
  obtain ⟨_, hs, hsb, h'⟩ : ∃ s : VertexSymbols E D V₀ D' V₀', IsVertexFamilyAlong l c c'
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      ρ σ A s ∧ s.HasOneLoopDegree e₀ e₀' w' κ M' ∧ (0 ≤ w' ∨ s.f₀ = 0) := by
    rcases hw' with hw | hw
    · exact hA.imp fun _ h ↦ ⟨h.1, h.2, .inl hw⟩
    · exact (hA.exists_symbol_zero hw le_rfl le_rfl).imp fun _ h ↦ ⟨h.1, h.2.1, .inr h.2.2⟩
  exact ⟨_, ht.comp hs, htb.comp_of_nonneg_or_eq_zero hsb h h'⟩

/-- **The bounds of a composite** of families with degrees which are not negative
(`comp_of_nonneg_or_apply_zero`). -/
theorem comp {Γ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y' a ↦ E₀') →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    (hΓ : IsOneLoopVertexFamily l c' c'' e₀' e₀'' σ τ Γ w κ M)
    (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w' κ M') (hw : 0 ≤ w) (hw' : 0 ≤ w')
    {v : ℝ} (hv : w + w' = v) :
    IsOneLoopVertexFamily l c c'' e₀ e₀'' ρ τ (fun a q b ↦ Γ a q b ∘L A a q b) v κ
      (6 * M * M') :=
  hΓ.comp_of_nonneg_or_apply_zero hA (.inl hw) (.inl hw') hv

/-- **The transposes have the same bounds.** -/
theorem adjoint (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A w κ M) :
    IsOneLoopVertexFamily l c' c e₀' e₀ σ ρ (fun a q b ↦ ContinuousLinearMap.adjoint (A a q b))
      w κ M := by
  obtain ⟨_, hs, hsb⟩ := hA
  exact ⟨_, hs.adjoint, hsb.adjoint⟩

/-- **The bounds of an inverse**, from those of the inverse at `0`: every insertion costs
`v + w + κ`, for the degree `v` of the inverse at `0`. -/
theorem ringInverse
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 _}
    (hA : IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ A w κ M) (hA₀ : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V₀) →ₗ[ℂ] (D → V₀)}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((RealForm.piLp (fun _ : Y a ↦ e₀) 2).extend
        (Ring.inverse (A a q 0) : _ →L[ℝ] _).toLinearMap)) fun p' _ ↦ g₀ p') {v : ℝ}
    (hg : IsSingularFactor v M' fun q ↦ e₀.cellL e₀ (g₀ q)) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ (fun a q b ↦ Ring.inverse (A a q b)) v (v + w + κ)
      (M' + 4 * M' ^ 2 * M + 16 * M' ^ 3 * M ^ 2) := by
  have := e₀.finiteDimensional_complex
  obtain ⟨_, hs, hsb⟩ := hA
  exact ⟨_, hs.ringInverse hA₀ hg₀, hsb.inverse hg hv hw⟩

end IsOneLoopVertexFamily

end CoreLean.WilsonLoop
