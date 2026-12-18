import ArcsFoldPlan
namespace FoldFitRoot806
theorem fit_of (hD : ArcsFold.ArcsMJ.KDeriv)
    (hK : ArcsFold.ArcsMJ.KerInvAssembly)
    (hF : ArcsFold.ArcsMJ.FitAssembly) : ArcsFold.ArcsMJ.ArcIntFit := hF (hK hD)
end FoldFitRoot806
