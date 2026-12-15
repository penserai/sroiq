.PHONY: pdf docker-pdf clean

pdf:
	pdflatex -interaction=nonstopmode sroiq-paper.tex
	bibtex sroiq-paper
	pdflatex -interaction=nonstopmode sroiq-paper.tex
	pdflatex -interaction=nonstopmode sroiq-paper.tex

docker-pdf:
	docker run --rm -v "$$PWD:/work" -w /work texlive/texlive:latest-small \
		sh -c "pdflatex -interaction=nonstopmode sroiq-paper.tex && bibtex sroiq-paper && pdflatex -interaction=nonstopmode sroiq-paper.tex && pdflatex -interaction=nonstopmode sroiq-paper.tex"

clean:
	rm -f *.aux *.bbl *.blg *.log *.out *.toc sroiq-paper.pdf
