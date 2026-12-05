TEX = pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

all: main.pdf

main.pdf: main.tex
	$(TEX) $(FLAGS) main.tex
	$(TEX) $(FLAGS) main.tex

clean:
	rm -f *.aux *.log *.out *.toc *.bbl *.blg *.fls *.fdb_latexmk *.synctex.gz

.PHONY: all clean
