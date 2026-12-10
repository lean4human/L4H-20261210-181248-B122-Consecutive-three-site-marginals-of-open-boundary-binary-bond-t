import Mathlib

open MvPolynomial Matrix

/-- Amplitude of eq. (state): `ψ_w = α A_{w_1} ⋯ A_{w_N} β` for `w ∈ {0,1}^N`
(binary physical dimension, bond dimension two, translation invariant). -/
noncomputable def mpsAmp (N : ℕ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (α β : Fin 2 → ℂ) (w : Fin N → Fin 2) : ℂ :=
  α ⬝ᵥ ((List.ofFn (fun i => A (w i))).prod *ᵥ β)

/-- The parametrized open-boundary model `OB(2,2,N)` (set of tensors of the form (state)). -/
def OBparam (N : ℕ) : Set ((Fin N → Fin 2) → ℂ) :=
  {ψ | ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (α β : Fin 2 → ℂ),
    ψ = fun w => mpsAmp N A α β w}

/-- `X_N`: the affine Zariski closure of `OB(2,2,N)` in `ℂ^{2^N}`. -/
def XN (N : ℕ) : Set ((Fin N → Fin 2) → ℂ) :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (OBparam N))

/-- Coherent contraction retaining the consecutive block of sites `a, …, a+m-1`
(0-indexed) and contracting every omitted site `i` with the covector `lam i`:
`(νψ)_u = ∑_{w : w restricted to the block = u} (∏_{i omitted} lam i (w i)) ψ_w`. -/
noncomputable def blockContract (N m a : ℕ) (lam : Fin N → Fin 2 → ℂ)
    (ψ : (Fin N → Fin 2) → ℂ) : (Fin m → Fin 2) → ℂ :=
  fun u => ∑ w : Fin N → Fin 2,
    if (∀ (i : Fin N) (j : Fin m), i.val = a + j.val → w i = u j) then
      (∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < a ∨ a + m ≤ i.val), lam i (w i)) * ψ w
    else 0

/-- The improper marginal `μ_a` of eq. (marginal):
`(μ_a ψ)_{ijk} = ∑_{u ∈ {0,1}^a} ∑_{v ∈ {0,1}^b} ψ_{uijkv}`, `b = N-3-a`. -/
noncomputable def marg (N a : ℕ) (ψ : (Fin N → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  blockContract N 3 a (fun _ _ => 1) ψ

/-- `f : V → W` is birational in the precise sense of the theorem: `f` maps `V` into `W`;
there is a polynomial `g` in the coordinates of the target with `W ∩ {g ≠ 0}` nonempty and a
rational map `F = p / q` (polynomial numerators, common polynomial denominator, `q ≠ 0` on the
chart) with `F(W ∩ {g ≠ 0}) ⊆ V`, `f ∘ F = id` on `W ∩ {g ≠ 0}` and `F ∘ f = id` on
`V ∩ {g ∘ f ≠ 0}`. -/
def BirationalVia {σ τ : Type} (V : Set (σ → ℂ)) (W : Set (τ → ℂ))
    (f : (σ → ℂ) → (τ → ℂ)) : Prop :=
  (∀ x ∈ V, f x ∈ W) ∧
  ∃ (g : MvPolynomial τ ℂ) (p : σ → MvPolynomial τ ℂ) (q : MvPolynomial τ ℂ),
    (∃ t ∈ W, eval t g ≠ 0) ∧
    (∀ t ∈ W, eval t g ≠ 0 →
      eval t q ≠ 0 ∧ (fun s => eval t (p s) / eval t q) ∈ V ∧
        f (fun s => eval t (p s) / eval t q) = t) ∧
    (∀ x ∈ V, eval (f x) g ≠ 0 →
      (fun s => eval (f x) (p s) / eval (f x) q) = x)

def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 4 ≤ N → ∀ a : ℕ, a + 3 ≤ N →
    BirationalVia (XN N) (XN 3) (marg N a) ∧
    (MvPolynomial.vanishingIdeal ℂ (XN N) : Ideal (MvPolynomial (Fin N → Fin 2) ℂ)).IsPrime ∧
    (MvPolynomial.vanishingIdeal ℂ (XN 3) : Ideal (MvPolynomial (Fin 3 → Fin 2) ℂ)).IsPrime
